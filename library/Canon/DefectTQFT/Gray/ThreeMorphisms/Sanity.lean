/-
Tests of the spaces of 3-morphisms.
-/
import Canon.DefectTQFT.Gray.BendPictures
import Canon.DefectTQFT.Gray.ThreeMorphisms
import Canon.Lemmas.DefectTQFT.Examples.ConstantTheory
import Canon.Lemmas.DefectTQFT.Gray.Realise.SphereCylinder
import Canon.Lemmas.DefectTQFT.Gray.Realise.SphereModels
import Canon.Lemmas.DefectTQFT.Gray.SphereTransition
import Canon.Lemmas.FurtherTheory.DefectColours.GrayCategory
import Mathlib.Tactic.NormNum

/-!
Any two spheres between two diagrams are joined by exactly one cylinder. So the space of
3-morphisms projects isomorphically on the value of the theory on each of them, and it is their
limit and their colimit. For the constant theory the compatible families are the constant ones, so
that a family with two values is not a 3-morphism. For the theory that counts colourings of lines
the 3-morphisms are matrices. The 3-morphisms between sequences of lines are the same whether or not
folds are allowed in other sequences.
-/

noncomputable section

open CategoryTheory

namespace DefectTQFT.GrayThreeMorphismsSanity

open StratifiedComplex

universe v u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {a b : A.data.D3} {f g : SurfaceWord A.data a b} {X X' : StepSequence G f g}

/-- Two diagrams of lines and folds have two different spheres, as one may have a vertex wherever
one likes. -/
theorem exists_ne_sphereDiagram (hglyph : glyph.IsLineOrFold) (X X' : StepSequence G f g) :
    ∃ r r' : SphereDiagram glyph X X', r ≠ r' := by
  obtain ⟨P⟩ := nonempty_presentation hglyph
  -- the places of the vertices
  let T (r : SphereDiagram glyph X X') : Set (Fin 3 → ℝ) :=
    (fun x => (r.chart.toHomeomorph x).1) '' {x | ∃ v ∈ r.obj.complex.vertices, x.1 = Pi.single v 1}
  let r : SphereDiagram glyph X X' := ⟨P.sphere X X', P.sphereChart X X', hglyph⟩
  have hinf : (cubeBoundary : Set (Fin 3 → ℝ)).Infinite := by
    refine Set.infinite_of_injOn_mapsTo (f := fun t : ℝ => (![0, t, 0] : Fin 3 → ℝ))
      (s := Set.Icc 0 1) (fun t _ t' _ h => by simpa using congrFun h 1) (fun t ht => ⟨fun i => ?_,
        0, Or.inl rfl⟩) (Set.Icc_infinite zero_lt_one)
    fin_cases i <;> simp [ht.1, ht.2]
  have hfin : (T r).Finite := by
    refine Set.Finite.image _ ?_
    refine Set.Finite.of_finite_image (f := Subtype.val)
      ((r.obj.complex.finite_vertices.image fun v => (Pi.single v 1 : ℕ → ℝ)).subset ?_)
      Subtype.val_injective.injOn
    rintro _ ⟨x, ⟨v, hv, hx⟩, rfl⟩
    exact ⟨v, hv, hx.symm⟩
  obtain ⟨p, hp, hp'⟩ := hinf.exists_notMem_finite hfin
  obtain ⟨N, φ, gP, hφ, v, hv, hvp⟩ := exists_sphere hglyph X X' hp
  refine ⟨r, ⟨N, φ, hglyph⟩, fun h => hp' ?_⟩
  obtain ⟨y, hy⟩ : ∃ y : N.complex.Space, y.1 = (Pi.single v 1 : ℕ → ℝ) :=
    ⟨⟨(Pi.single v 1 : ℕ → ℝ), mem_points_of_mem_faces (s := {v}) hv
      (fun j => by by_cases h : j = v <;> simp [h])
      (fun j hj => Pi.single_eq_of_ne (by simpa using hj) _) (by simp)⟩, rfl⟩
  rw [h]
  exact ⟨y, ⟨v, hv, hy⟩, ((hφ y).trans (evalAt_single_point gP y hy)).trans hvp⟩

/-- A sphere is joined to itself by the identity, cylinders compose, and between two spheres there
is exactly one cylinder, which is invertible. -/
theorem cylinder_laws (r r' r'' : SphereDiagram glyph X X') :
    r.IsTransition r (𝟙 r.obj) ∧ (∃! t, r.IsTransition r' t) ∧
      (∀ t t', r.IsTransition r' t → r'.IsTransition r'' t' → r.IsTransition r'' (t ≫ t')) ∧
      ∀ t, r.IsTransition r' t → IsIso t := by
  refine ⟨r.isTransition_id, ⟨_, r.isTransition_transition r', fun _ h => h.eq_transition⟩,
    fun _ _ h h' => h.trans h', fun t ht => ⟨r'.transition r, ?_, ?_⟩⟩
  · exact (ht.trans (r'.isTransition_transition r)).unique r.isTransition_id
  · exact ((r'.isTransition_transition r).trans ht).unique r'.isTransition_id

section Stacked

open MonoidalCategory

attribute [local instance 2000] MonoidalCategory.toMonoidalCategoryStruct

/-- A cylinder may also be drawn with the cube over `X'` stacked on top of it, if the product over
`X'` fills the hole of that cube. -/
theorem isTransition_stackedCube (r r' : SphereDiagram glyph X X') (s : SphereDiagram glyph X' X')
    {V : DefectBordism (DefectObj.empty D) s.obj}
    (hV : V.IsBall (productMark glyph X') ![1, 1, 1] s.chart)
    {W : DefectBordism (r.obj.tensor s.obj) r'.obj}
    (hW : W.IsBallWithHoles (vcompMark glyph X X' X') ![1, 1, 2] r'.chart r.chart 0 s.chart
      (Pi.single 2 1)) :
    r.IsTransition r'
      ((ρ_ r.obj).inv ≫ (r.obj ◁ (V.toHom : 𝟙_ (DefectObj D) ⟶ s.obj)) ≫ W.toHom) :=
  SphereDiagram.isTransition_iff.2 (isSphereTransfer_stackedCube r.isLineOrFold hV hW)

end Stacked

variable {k : Type v} [Field k] (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Braided]

/-- The space of 3-morphisms is the value of the theory on any representing sphere: a family is
determined by one member, and every vector is a member. -/
theorem bijective_component (r : SphereDiagram glyph X X') :
    Function.Bijective fun φ : threeMorphisms glyph Z X X' => φ.1 r := by
  refine ⟨fun φ ψ h => Subtype.ext (funext fun r' => ?_), fun v => ⟨threeMorphisms.extend r v, ?_⟩⟩
  · rw [← φ.2 r r' _ (r.isTransition_transition r'), ← ψ.2 r r' _ (r.isTransition_transition r')]
    exact congrArg (Z.map (r.transition r')) h
  · show Z.map (r.transition r) v = v
    rw [← r.isTransition_id.eq_transition, CategoryTheory.Functor.map_id]
    rfl

variable {V : Type v} [AddCommGroup V] [Module k V]

/-- The space of 3-morphisms is the limit of the values on the spheres: linear maps to all of them
that respect the cylinders are the members of exactly one linear map. -/
theorem existsUnique_lift (F : ∀ r : SphereDiagram glyph X X', V →ₗ[k] Z.obj r.obj)
    (hF : ∀ r r' t, r.IsTransition r' t → ∀ v, Z.map t (F r v) = F r' v) :
    ∃! Φ : V →ₗ[k] threeMorphisms glyph Z X X', ∀ v r, (Φ v).1 r = F r v :=
  ⟨{ toFun := fun v => ⟨fun r => F r v, fun r r' t ht => hF r r' t ht v⟩
     map_add' := fun v w => Subtype.ext (funext fun r => map_add (F r) v w)
     map_smul' := fun x v => Subtype.ext (funext fun r => map_smul (F r) x v) },
    fun _ _ => rfl, fun _ h => LinearMap.ext fun v => Subtype.ext (funext fun r => h v r)⟩

/-- It is also their colimit: linear maps from all of them that respect the cylinders come from
exactly one linear map. -/
theorem existsUnique_desc (hglyph : glyph.IsLineOrFold)
    (F : ∀ r : SphereDiagram glyph X X', Z.obj r.obj →ₗ[k] V)
    (hF : ∀ r r' t, r.IsTransition r' t → ∀ v, F r' (Z.map t v) = F r v) :
    ∃! Φ : threeMorphisms glyph Z X X' →ₗ[k] V, ∀ φ r, Φ φ = F r (φ.1 r) := by
  obtain ⟨r, -⟩ := exists_ne_sphereDiagram hglyph X X'
  refine ⟨(F r).comp ((LinearMap.proj r).comp (threeMorphisms glyph Z X X').subtype),
    fun φ r' => ?_, fun Φ h => LinearMap.ext fun φ => h φ r⟩
  exact (hF r r' _ (r.isTransition_transition r') _).symm.trans
    (congrArg (F r') (φ.2 r r' _ (r.isTransition_transition r')))

/-- In the constant theory the families that are 3-morphisms are exactly the constant ones. -/
theorem constant_mem_iff
    (φ : ∀ r : SphereDiagram glyph X X', (ConstantTheory.theory D k).obj r.obj) :
    φ ∈ threeMorphisms glyph (ConstantTheory.theory D k) X X' ↔
      ∀ r r' : SphereDiagram glyph X X', (φ r : k) = φ r' :=
  ⟨fun h r r' => h r r' _ (r.isTransition_transition r'), fun h r r' _ _ => h r r'⟩

/-- Some family is not a 3-morphism: one that is one on a single sphere and zero on another. -/
theorem exists_notMem (hglyph : glyph.IsLineOrFold) (X X' : StepSequence G f g) :
    ∃ φ, φ ∉ threeMorphisms glyph (ConstantTheory.theory D k) X X' := by
  classical
  obtain ⟨r, r', hr⟩ := exists_ne_sphereDiagram hglyph X X'
  refine ⟨fun s => if s = r then (1 : k) else (0 : k), fun h => ?_⟩
  have h' := (constant_mem_iff _).1 h r r'
  simp [hr.symm] at h'
  exact one_ne_zero (α := k) h'

open FurtherTheory.DefectColours in
/-- In the theory that counts the colourings of lines by `n` colours, the 3-morphisms from a
sequence of `p` lines to one of `q` lines are the matrices with rows and columns for the colours of
these lines: the space has dimension `n ^ (p + q)`. -/
theorem finrank_colours {Γ : Type} [Inhabited Γ] [Finite Γ] {k : Type} [Field k]
    (X X' : StepSequence LineLabel f g) :
    Module.finrank k (threeMorphisms LineLabel.glyph (colours D Γ k) X X') =
      Nat.card Γ ^ (X.gens.length + X'.gens.length) := by
  obtain ⟨P⟩ := nonempty_presentation (LineLabel.isLineOrFold_glyph (A := A))
  let e : threeMorphisms LineLabel.glyph (colours D Γ k) X X' →ₗ[k]
      (colours D Γ k).obj (P.sphere X X') :=
    (LinearMap.proj (P.sphereDiagram X X')).comp (Submodule.subtype _)
  exact (LinearEquiv.ofBijective e (bijective_component _ (P.sphereDiagram X X'))).finrank_eq.trans
    (finrank_sphere P X X')

section Folds

/-- A line of `T'_Z` as a line of `T_Z`. -/
def foldedLine {c d : A.data.D3} {s t : SurfaceWord A.data c d} (l : LineLabel s t) :
    FoldedLabel s t :=
  if h : l.sign = 1 then .inl (.inr ⟨l.label, l.fold_eq.trans (if_pos h)⟩)
  else .inl (.inl ⟨l.label, l.fold_eq.trans (if_neg h)⟩)

theorem glyph_foldedLine {c d : A.data.D3} {s t : SurfaceWord A.data c d} (l : LineLabel s t) :
    FoldedLabel.glyph (foldedLine l) = LineLabel.glyph l := by
  rcases Int.units_eq_one_or l.sign with h | h <;>
    simp [foldedLine, h, FoldedLabel.glyph, LineLabel.glyph]

/-- A 2-morphism of `T'_Z` as one of `T_Z`, where it has no fold. -/
def folded : ∀ {g : SurfaceWord A.data a b}, StepSequence LineLabel f g → FoldedSequence f g
  | _, .nil => .nil
  | _, .cons p s => .cons (folded p)
      ⟨s.start, s.finish, s.left, s.src, s.tgt, s.right, foldedLine s.gen, s.src_eq, s.tgt_eq⟩

theorem length_folded : ∀ {g : SurfaceWord A.data a b} (X : StepSequence LineLabel f g),
    (folded X).gens.length = X.gens.length
  | _, .nil => rfl
  | _, .cons p s => by simp [folded, StepSequence.gens, length_folded p]

theorem drawingAt_folded (τ x : ℝ) :
    ∀ {g : SurfaceWord A.data a b} (X : StepSequence LineLabel f g),
      (folded X).drawingAt FoldedLabel.glyph τ x = X.drawingAt LineLabel.glyph τ x
  | _, .nil => rfl
  | _, .cons p s => by
    simp only [folded, StepSequence.drawingAt, length_folded, drawingAt_folded τ x p]
    congr 1
    simp only [Step.drawing, glyph_foldedLine]

theorem sphereMark_folded (X X' : StepSequence LineLabel f g) :
    sphereMark FoldedLabel.glyph (folded X) (folded X') = sphereMark LineLabel.glyph X X' := by
  funext q
  simp only [sphereMark, StepSequence.drawing, drawingAt_folded, length_folded]

/-- A sphere of `T'_Z` is one of `T_Z`. -/
def foldedSphere {X X' : StepSequence LineLabel f g} (r : SphereDiagram LineLabel.glyph X X') :
    SphereDiagram FoldedLabel.glyph (folded X) (folded X') :=
  ⟨r.obj, ⟨r.chart.toHomeomorph, by rw [sphereMark_folded]; exact r.chart.exists_iso⟩,
    FoldedLabel.isLineOrFold_glyph⟩

theorem bijective_foldedSphere (X X' : StepSequence LineLabel f g) :
    Function.Bijective (foldedSphere (X := X) (X' := X')) := by
  refine ⟨fun r r' h => ?_, fun r => ⟨⟨r.obj, ⟨r.chart.toHomeomorph, ?_⟩,
    LineLabel.isLineOrFold_glyph⟩, rfl⟩⟩
  · obtain ⟨N, ⟨φ, hφ⟩, hl⟩ := r
    obtain ⟨N', ⟨φ', hφ'⟩, hl'⟩ := r'
    simp only [foldedSphere] at h
    obtain ⟨rfl, h⟩ := h
    simp
  · rw [← sphereMark_folded]
    exact r.chart.exists_iso

/-- Between sequences of lines the 3-morphisms of `T_Z` are those of `T'_Z`, so the folds that other
sequences may have make no difference. -/
theorem mem_folded_iff (X X' : StepSequence LineLabel f g)
    (φ : ∀ r : SphereDiagram FoldedLabel.glyph (folded X) (folded X'), Z.obj r.obj) :
    φ ∈ threeMorphisms FoldedLabel.glyph Z (folded X) (folded X') ↔
      (fun r => φ (foldedSphere r)) ∈ threeMorphisms LineLabel.glyph Z X X' := by
  have h : ∀ (r r' : SphereDiagram LineLabel.glyph X X') (t : r.obj ⟶ r'.obj),
      (foldedSphere r).IsTransition (foldedSphere r') t ↔ r.IsTransition r' t := fun r r' t => by
    refine (SphereDiagram.isTransition_iff (r := foldedSphere r) (r' := foldedSphere r')
      (t := t)).trans (Iff.trans ?_ SphereDiagram.isTransition_iff.symm)
    exact iff_of_eq (congrArg (fun m => IsSphereTransfer m (fun x => (r.chart.toHomeomorph x).1)
      (fun x => (r'.chart.toHomeomorph x).1) t) (sphereMark_folded X X'))
  refine ⟨fun H r r' t ht => H (foldedSphere r) (foldedSphere r') t ((h r r' t).2 ht),
    fun H r r' t ht => ?_⟩
  obtain ⟨r, rfl⟩ := (bijective_foldedSphere X X').2 r
  obtain ⟨r', rfl⟩ := (bijective_foldedSphere X X').2 r'
  exact H r r' t ((h r r' t).1 ht)

end Folds

end DefectTQFT.GrayThreeMorphismsSanity

end
