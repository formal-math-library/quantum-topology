import Canon.AlgebraicTopology.Spectrum.Symmetric.Injective
import Canon.AlgebraicTopology.Spectrum.Symmetric.StableEquivalence

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HomotopicalAlgebra

namespace SSet.SymmetricSpectrum

/-- The identity of a simplicial set is a weak equivalence. -/
theorem isWeakEquivalence_id (K : SSet.{u}) : SSet.IsWeakEquivalence (𝟙 K) := fun _ _ =>
  ⟨fun g => ⟨g, by rw [Category.id_comp]; exact Relation.EqvGen.refl _⟩,
    fun h h' hh => by simpa only [Category.id_comp] using hh⟩

/-- Level cofibrations are exactly the monomorphisms of symmetric spectra (levelwise monos). -/
theorem levelCofibrations_eq_levelMonomorphisms :
    levelCofibrations.{u} = levelMonomorphisms.{u} := by
  ext X Y f
  exact forall_congr' fun n => SSet.modelCategoryQuillen.cofibration_iff _

/-- The identity of a symmetric spectrum is a level cofibration. -/
theorem levelCofibrations_id (X : SSet.SymmetricSpectrum.{u}) : levelCofibrations (𝟙 X) := by
  rw [levelCofibrations_eq_levelMonomorphisms]
  intro n
  exact inferInstanceAs (Mono (𝟙 (X.X n)))

/-- The identity of a symmetric spectrum is a level trivial cofibration. -/
theorem levelTrivialCofibrations_id (X : SSet.SymmetricSpectrum.{u}) :
    levelTrivialCofibrations (𝟙 X) :=
  fun n => ⟨levelCofibrations_id X n, isWeakEquivalence_id _⟩

/-- HSS's level trivial cofibrations are Schwede's level acyclic cofibrations. -/
theorem levelTrivialCofibrations_eq_levelAcyclicCofibrations :
    levelTrivialCofibrations.{u} = levelAcyclicCofibrations.{u} := by
  ext X Y f
  refine Iff.trans ?_ (MorphismProperty.inf_iff _ _ f).symm
  exact ⟨fun h => ⟨fun n => (h n).1, fun n => (h n).2⟩, fun h n => ⟨h.1 n, h.2 n⟩⟩

/-- The identity of a symmetric spectrum is a level acyclic cofibration. -/
theorem levelAcyclicCofibrations_id (X : SSet.SymmetricSpectrum.{u}) :
    levelAcyclicCofibrations (𝟙 X) :=
  levelTrivialCofibrations_eq_levelAcyclicCofibrations ▸ levelTrivialCofibrations_id X

namespace MappingCylinder

variable {X Y : SSet.SymmetricSpectrum.{u}} {f : X ⟶ Y} (M : MappingCylinder f)

/-- The defining property of the retraction. -/
theorem retraction_spec :
    M.inr ≫ M.retraction = 𝟙 Y ∧ M.cyl.comp M.retraction = .ofHom f Δ[1] := by
  unfold retraction
  exact (M.isPushout Y (𝟙 Y) (.ofHom f Δ[1]) fun n => by
    change ι₀ ≫ fst _ _ ≫ Hom.app f n = Hom.app f n ≫ 𝟙 _
    rw [ι₀_fst_assoc, Category.comp_id]).exists.choose_spec

/-- `f = r ∘ i`: the front inclusion followed by the retraction is `f`. -/
theorem incl_comp_retraction : M.incl ≫ M.retraction = f := by
  apply SymmetricSpectrum.Hom.ext
  funext n
  have h := congrArg (fun H : HalfSmashHom X Δ[1] Y => H.app n) M.retraction_spec.2
  change ι₁ ≫ M.cyl.app n ≫ Hom.app M.retraction n = Hom.app f n
  change M.cyl.app n ≫ Hom.app M.retraction n = fst _ _ ≫ Hom.app f n at h
  rw [h, ι₁_fst_assoc]

/-- `r ∘ g = id_Y`: the retraction splits the inclusion of the target. -/
theorem inr_comp_retraction : M.inr ≫ M.retraction = 𝟙 Y := M.retraction_spec.1

/-- Maps out of `Mf` are determined by their restrictions along `g` and `s`. -/
theorem hom_ext {Z : SSet.SymmetricSpectrum.{u}} {m m' : M.spectrum ⟶ Z}
    (h₁ : M.inr ≫ m = M.inr ≫ m') (h₂ : M.cyl.comp m = M.cyl.comp m') : m = m' := by
  refine (M.isPushout Z (M.inr ≫ m') (M.cyl.comp m') fun n => ?_).unique ⟨h₁, h₂⟩ ⟨rfl, rfl⟩
  change ι₀ ≫ M.cyl.app n ≫ Hom.app m' n = Hom.app f n ≫ Hom.app M.inr n ≫ Hom.app m' n
  rw [reassoc_of% (M.w n)]

/-- Under the map `Mf → Z` induced by `s'`, the front inclusion `i` goes to the end `s' ∘ (X ∧ i₁)`
at vertex `1` (the end opposite to the one glued to `Y`). -/
theorem incl_comp_eq_end {Z : SSet.SymmetricSpectrum.{u}} (m : M.spectrum ⟶ Z)
    (s' : HalfSmashHom X Δ[1] Z) (hm : M.cyl.comp m = s') (n : ℕ) :
    Hom.app (M.incl ≫ m) n = ι₁ ≫ s'.app n := by
  subst hm
  exact Category.assoc _ _ _

/-- A map `∗ ∧ K₊ → Z` out of the trivial spectrum is unique (its levels kill `∗ × K`). -/
theorem halfSmashHom_trivial_eq {K : SSet.{u}} {Z : SSet.SymmetricSpectrum.{u}}
    (H H' : HalfSmashHom trivial.{u} K Z) : H = H' := by
  refine HalfSmashHom.ext (funext fun n => ?_)
  have h : (𝟙 _ ▷ K) ≫ H.app n = toUnit _ ≫ Z.base n := H.base n
  have h' : (𝟙 _ ▷ K) ≫ H'.app n = toUnit _ ≫ Z.base n := H'.base n
  rw [id_whiskerRight, Category.id_comp] at h h'
  rw [h, h']

/-- Degenerate case `X = ∗`: the cylinder of `∗ → Y` is `Y` itself, `g : Y → M(∗ → Y)` an iso. -/
theorem isIso_inr_fromTrivial {Y : SSet.SymmetricSpectrum.{u}}
    (M : MappingCylinder (fromTrivial Y)) : IsIso M.inr :=
  ⟨⟨M.retraction, M.inr_comp_retraction, M.hom_ext
    (by rw [reassoc_of% M.inr_comp_retraction, Category.comp_id])
    (halfSmashHom_trivial_eq _ _)⟩⟩

end MappingCylinder

/-- `Fₙ` sends every member of `P` into `FP`, for every `n ≥ 0` (including `n = 0`). -/
theorem freeProlongation_map_mem [toSymmetricSequence.{u}.IsRightAdjoint]
    {P : MorphismProperty PointedSSet.{u}} {A B : PointedSSet.{u}} {f : A ⟶ B} (hf : P f)
    (n : ℕ) : freeProlongation P ((free n).map f) :=
  ⟨n, A, B, f, hf, rfl⟩

/-- The prolongation of the empty set of maps is empty. -/
theorem freeProlongation_bot [toSymmetricSequence.{u}.IsRightAdjoint] :
    freeProlongation (⊥ : MorphismProperty PointedSSet.{u}) = ⊥ := by
  ext X Y g
  exact ⟨fun ⟨_, _, _, _, hf, _⟩ => (hf : False).elim, fun h => (h : False).elim⟩

/-- The first component of `Map⟨f,g⟩` is the restriction `f* : Map(V, X) → Map(U, X)`. -/
theorem mappingSpaceCorner_hom_fst {U V X Y : SSet.SymmetricSpectrum.{u}} (f : U ⟶ V)
    (g : X ⟶ Y) :
    (mappingSpaceCorner f g).hom ≫
        (Functor.PullbackObjObj.ofHasPullback mappingSpaceFunctor f g).fst =
      mappingSpaceMap f (𝟙 X) :=
  (Functor.PullbackObjObj.ofHasPullback mappingSpaceFunctor f g).π_fst

/-- The corner map `Map⟨id_V, g⟩` is an isomorphism. -/
theorem isIso_mappingSpaceCorner_id {V X Y : SSet.SymmetricSpectrum.{u}} (g : X ⟶ Y) :
    IsIso (mappingSpaceCorner (𝟙 V) g).hom := by
  let P := Functor.PullbackObjObj.ofHasPullback mappingSpaceFunctor.{u} (𝟙 V) g
  have e : ∀ Z, (mappingSpaceFunctor.{u}.map (𝟙 V).op).app Z = 𝟙 _ := fun Z => by
    simp only [op_id, CategoryTheory.Functor.map_id, NatTrans.id_app]
  refine ⟨⟨P.fst, P.π_fst.trans (e X), P.hom_ext ?_ ?_⟩⟩
  · change (P.fst ≫ P.π) ≫ P.fst = 𝟙 _ ≫ P.fst
    rw [Category.assoc, P.π_fst, e, Category.comp_id, Category.id_comp]
  · change (P.fst ≫ P.π) ≫ P.snd = 𝟙 _ ≫ P.snd
    rw [Category.assoc, P.π_snd, Category.id_comp, P.isPullback.w, e, Category.comp_id]

end SSet.SymmetricSpectrum

namespace PointedSSet

/-- `I∂` contains the `r = 0` boundary inclusion `∂Δ[0]₊ = ∗ → Δ[0]₊ = S⁰`. -/
theorem boundaryInclusions_zero :
    boundaryInclusions ((disjointBasepoint SSet.{u}).map ∂Δ[0].ι) :=
  MorphismProperty.ofHoms.mk 0

/-- `I∂` is the image under `(−)₊` of Mathlib's generating cofibrations `I`. -/
theorem boundaryInclusions_iff {A B : PointedSSet.{u}} (f : A ⟶ B) :
    boundaryInclusions f ↔ ∃ (K L : SSet.{u}) (i : K ⟶ L), SSet.modelCategoryQuillen.I i ∧
      Arrow.mk f = Arrow.mk ((disjointBasepoint SSet.{u}).map i) := by
  constructor
  · rintro ⟨r⟩
    exact ⟨_, _, _, SSet.modelCategoryQuillen.boundary_ι_mem_I r, rfl⟩
  · rintro ⟨K, L, i, hi, h⟩
    obtain ⟨r, hr⟩ := (MorphismProperty.ofHoms_iff _ _).1 hi
    exact (MorphismProperty.ofHoms_iff _ _).2
      ⟨r, h.trans (congrArg (disjointBasepoint SSet.{u}).mapArrow.obj hr)⟩

/-- `IΛ` contains the outer horn `Λ¹[1]₊ → Δ[1]₊` (`k = r`). -/
theorem hornInclusions_outer :
    hornInclusions ((disjointBasepoint SSet.{u}).map Λ[1, 1].ι) :=
  MorphismProperty.ofHoms.mk (⟨0, 1⟩ : Σ n : ℕ, Fin (n + 2))

/-- `IΛ` is the image under `(−)₊` of Mathlib's generating trivial cofibrations `J`. -/
theorem hornInclusions_iff {A B : PointedSSet.{u}} (f : A ⟶ B) :
    hornInclusions f ↔ ∃ (K L : SSet.{u}) (j : K ⟶ L), SSet.modelCategoryQuillen.J j ∧
      Arrow.mk f = Arrow.mk ((disjointBasepoint SSet.{u}).map j) := by
  constructor
  · rintro ⟨p⟩
    refine ⟨_, _, _, ?_, rfl⟩
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff]
    exact ⟨p.1, ⟨p.2⟩⟩
  · rintro ⟨K, L, j, hj, h⟩
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
    obtain ⟨n, hj⟩ := hj
    obtain ⟨i, hi⟩ := (MorphismProperty.ofHoms_iff _ _).1 hj
    exact (MorphismProperty.ofHoms_iff _ _).2
      ⟨⟨n, i⟩, h.trans (congrArg (disjointBasepoint SSet.{u}).mapArrow.obj hi)⟩

end PointedSSet

noncomputable section

namespace SSet.SymmetricSpectrum.CylinderModel

/-- The basepoint of `Xₙ` in simplicial degree `k`. -/
def pt (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ) : (X.X n).obj k :=
  (X.base n).app k PUnit.unit

/-- The vertex `0` of `Δ[1]` as a (degenerate) `k`-simplex. -/
def zero (k : SimplexCategoryᵒᵖ) : (Δ[1] : SSet.{u}).obj k :=
  (SSet.const (X := 𝟙_ SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm 0)).app k PUnit.unit

variable {X Y : SSet.SymmetricSpectrum.{u}}

/-- A simplex of a product of simplicial sets from its two components. -/
def pair {A B : SSet.{u}} {k : SimplexCategoryᵒᵖ} (a : A.obj k) (b : B.obj k) :
    (A ⊗ B).obj k :=
  (a, b)

/-- Simplicial operators fix the basepoint. -/
theorem pt_map (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) {k k' : SimplexCategoryᵒᵖ}
    (θ : k ⟶ k') : (X.X n).map θ (pt X n k) = pt X n k' :=
  (NatTrans.naturality_apply (X.base n) θ PUnit.unit).symm

/-- Simplicial operators fix the vertex `0`. -/
theorem zero_map {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') :
    (Δ[1] : SSet.{u}).map θ (zero k) = zero k' :=
  (NatTrans.naturality_apply
    (SSet.const (X := 𝟙_ SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm 0)) θ PUnit.unit).symm

/-- Maps of spectra preserve basepoints. -/
theorem hom_pt (f : X ⟶ Y) (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    (Hom.app f n).app k (pt X n k) = pt Y n k :=
  types_congr_hom (NatTrans.congr_app (Hom.base f n) k) PUnit.unit

/-- Maps of spectra commute with simplicial operators. -/
theorem hom_map (f : X ⟶ Y) (n : ℕ) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (x : (X.X n).obj k) :
    (Hom.app f n).app k' ((X.X n).map θ x) = (Y.X n).map θ ((Hom.app f n).app k x) :=
  NatTrans.naturality_apply (Hom.app f n) θ x

/-- Maps of spectra are equivariant. -/
theorem hom_act (f : X ⟶ Y) (n : ℕ) (γ : Equiv.Perm (Fin n)) (k : SimplexCategoryᵒᵖ)
    (x : (X.X n).obj k) :
    (Hom.app f n).app k ((X.act n γ).hom.app k x) =
      (Y.act n γ).hom.app k ((Hom.app f n).app k x) :=
  types_congr_hom (NatTrans.congr_app (Hom.act f n γ) k) x

/-- Maps of spectra commute with the structure maps. -/
theorem hom_σ (f : X ⟶ Y) (n : ℕ) (k : SimplexCategoryᵒᵖ) (x : (X.X n).obj k)
    (s : (Δ[1] : SSet.{u}).obj k) :
    (Hom.app f (n + 1)).app k ((X.σ n).app k (x, s)) =
      (Y.σ n).app k ((Hom.app f n).app k x, s) :=
  types_congr_hom (NatTrans.congr_app (Hom.σ f n) k) (x, s)

/-- The `Σₙ`-action fixes the basepoint. -/
theorem act_pt (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) (γ : Equiv.Perm (Fin n))
    (k : SimplexCategoryᵒᵖ) : (X.act n γ).hom.app k (pt X n k) = pt X n k :=
  types_congr_hom (NatTrans.congr_app (X.act_base n γ) k) PUnit.unit

/-- The structure map sends the basepoint to the basepoint. -/
theorem σ_pt (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (s : (Δ[1] : SSet.{u}).obj k) : (X.σ n).app k (pt X n k, s) = pt X (n + 1) k :=
  types_congr_hom (NatTrans.congr_app (X.σ_base n) k) (PUnit.unit, s)

/-- The structure map kills `Xₙ × ∂Δ[1]`. -/
theorem σ_boundary (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (x : (X.X n).obj k) (s : (∂Δ[1] : SSet.{u}).obj k) :
    (X.σ n).app k (x, (∂Δ[1]).ι.app k s) = pt X (n + 1) k :=
  types_congr_hom (NatTrans.congr_app (X.σ_boundary n) k) (x, s)

variable (X Y) in
/-- The `k`-simplices of `(Mf)ₙ`: those of `Yₙ`, and the pairs `(x, t)` with `x ≠ ∗`
and `t ≠ 0`. -/
def Cyl (n : ℕ) (k : SimplexCategoryᵒᵖ) : Type u :=
  (Y.X n).obj k ⊕
    {p : (X.X n).obj k × (Δ[1] : SSet.{u}).obj k // p.1 ≠ pt X n k ∧ p.2 ≠ zero k}

variable (f : X ⟶ Y)

open Classical in
/-- The normal form of `(x, t) ∈ Xₙ × Δ[1]`: `f x` if `t = 0`, the basepoint if
`x = ∗`, else the pair itself. -/
def mk {n : ℕ} {k : SimplexCategoryᵒᵖ} (x : (X.X n).obj k) (t : (Δ[1] : SSet.{u}).obj k) :
    Cyl X Y n k :=
  if ht : t = zero k then .inl ((Hom.app f n).app k x)
  else if hx : x = pt X n k then .inl (pt Y n k) else .inr ⟨(x, t), hx, ht⟩

/-- A function out of `Cyl` from one on `Yₙ` and one on `Xₙ × Δ[1]`. -/
def desc {n : ℕ} {k : SimplexCategoryᵒᵖ} {Z : Type*} (g : (Y.X n).obj k → Z)
    (s : (X.X n).obj k → (Δ[1] : SSet.{u}).obj k → Z) : Cyl X Y n k → Z :=
  Sum.elim g fun p => s p.1.1 p.1.2

/-- A pair off the identifications is its own normal form. -/
theorem mk_inr {n : ℕ} {k : SimplexCategoryᵒᵖ}
    (p : {p : (X.X n).obj k × (Δ[1] : SSet.{u}).obj k // p.1 ≠ pt X n k ∧ p.2 ≠ zero k}) :
    mk f p.1.1 p.1.2 = .inr p := by
  obtain ⟨⟨x, t⟩, hx, ht⟩ := p
  exact (dif_neg (show ¬t = zero k from ht)).trans (dif_neg (show ¬x = pt X n k from hx))

/-- `(x, 0)` is `f x`. -/
theorem mk_zero {n : ℕ} {k : SimplexCategoryᵒᵖ} (x : (X.X n).obj k) :
    mk f x (zero k) = .inl ((Hom.app f n).app k x) :=
  dif_pos rfl

/-- `(∗, t)` is the basepoint. -/
theorem mk_pt {n : ℕ} {k : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj k) :
    mk f (pt X n k) t = .inl (pt Y n k) := by
  by_cases ht : t = zero k
  · exact (dif_pos ht).trans (congrArg Sum.inl (hom_pt f n k))
  · exact (dif_neg ht).trans (dif_pos rfl)

/-- `desc` on a normal form, when the two pieces agree on the identifications. -/
theorem desc_mk {n : ℕ} {k : SimplexCategoryᵒᵖ} {Z : Type*} (g : (Y.X n).obj k → Z)
    (s : (X.X n).obj k → (Δ[1] : SSet.{u}).obj k → Z)
    (h₀ : ∀ x, s x (zero k) = g ((Hom.app f n).app k x))
    (h₁ : ∀ t, s (pt X n k) t = g (pt Y n k))
    (x : (X.X n).obj k) (t : (Δ[1] : SSet.{u}).obj k) : desc g s (mk f x t) = s x t := by
  by_cases ht : t = zero k
  · subst ht; rw [mk_zero]; exact (h₀ x).symm
  by_cases hx : x = pt X n k
  · subst hx; rw [mk_pt]; exact (h₁ t).symm
  exact (congrArg (desc g s) (mk_inr f ⟨(x, t), hx, ht⟩)).trans rfl

/-- The simplicial operators of `(Mf)ₙ`. -/
def cylMap (n : ℕ) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') :
    Cyl X Y n k → Cyl X Y n k' :=
  desc (fun y => .inl ((Y.X n).map θ y))
    (fun x t => mk f ((X.X n).map θ x) ((Δ[1] : SSet.{u}).map θ t))

/-- Simplicial operators act on normal forms coordinatewise. -/
theorem cylMap_mk (n : ℕ) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (x : (X.X n).obj k)
    (t : (Δ[1] : SSet.{u}).obj k) :
    cylMap f n θ (mk f x t) = mk f ((X.X n).map θ x) ((Δ[1] : SSet.{u}).map θ t) :=
  desc_mk f _ _ (fun x => by rw [zero_map, mk_zero, hom_map])
    (fun t => by rw [pt_map, mk_pt, pt_map]) x t

/-- The identity operator acts trivially. -/
theorem cylMap_id (n : ℕ) {k : SimplexCategoryᵒᵖ} (c : Cyl X Y n k) :
    cylMap f n (𝟙 k) c = c := by
  rcases c with y | p
  · exact congrArg Sum.inl (Functor.map_id_apply (Y.X n) k y)
  · rw [← mk_inr f p, cylMap_mk, Functor.map_id_apply, Functor.map_id_apply]

/-- The operators compose. -/
theorem cylMap_comp (n : ℕ) {k k' k'' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (θ' : k' ⟶ k'')
    (c : Cyl X Y n k) : cylMap f n (θ ≫ θ') c = cylMap f n θ' (cylMap f n θ c) := by
  rcases c with y | p
  · exact congrArg Sum.inl (Functor.map_comp_apply (Y.X n) θ θ' y)
  · rw [← mk_inr f p, cylMap_mk, cylMap_mk, cylMap_mk, Functor.map_comp_apply,
      Functor.map_comp_apply]

/-- The level `(Mf)ₙ`, the reduced mapping cylinder of `fₙ`. -/
def level (n : ℕ) : SSet.{u} where
  obj k := Cyl X Y n k
  map θ := ↾(cylMap f n θ)
  map_id _ := ConcreteCategory.hom_ext _ _ fun c => cylMap_id f n c
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun c => cylMap_comp f n θ θ' c

/-- `γ ∈ Σₙ` acting on `(Mf)ₙ`, through `Yₙ` and through `Xₙ`. -/
def actFun (n : ℕ) (γ : Equiv.Perm (Fin n)) {k : SimplexCategoryᵒᵖ} :
    Cyl X Y n k → Cyl X Y n k :=
  desc (fun y => .inl ((Y.act n γ).hom.app k y)) (fun x t => mk f ((X.act n γ).hom.app k x) t)

/-- The action on normal forms. -/
theorem actFun_mk (n : ℕ) (γ : Equiv.Perm (Fin n)) {k : SimplexCategoryᵒᵖ}
    (x : (X.X n).obj k) (t : (Δ[1] : SSet.{u}).obj k) :
    actFun f n γ (mk f x t) = mk f ((X.act n γ).hom.app k x) t :=
  desc_mk f _ _ (fun x => by rw [mk_zero, hom_act]) (fun t => by rw [act_pt, mk_pt, act_pt]) x t

/-- The action commutes with simplicial operators. -/
theorem actFun_cylMap (n : ℕ) (γ : Equiv.Perm (Fin n)) {k k' : SimplexCategoryᵒᵖ}
    (θ : k ⟶ k') (c : Cyl X Y n k) :
    actFun f n γ (cylMap f n θ c) = cylMap f n θ (actFun f n γ c) := by
  rcases c with y | p
  · exact congrArg Sum.inl (NatTrans.naturality_apply (Y.act n γ).hom θ y)
  · rw [← mk_inr f p, cylMap_mk, actFun_mk, actFun_mk, cylMap_mk, NatTrans.naturality_apply]

/-- The action is a left action. -/
theorem actFun_mul (n : ℕ) (γ δ : Equiv.Perm (Fin n)) {k : SimplexCategoryᵒᵖ}
    (c : Cyl X Y n k) : actFun f n γ (actFun f n δ c) = actFun f n (γ * δ) c := by
  have e : (X.act n (γ * δ)).hom = (X.act n δ).hom ≫ (X.act n γ).hom := by
    rw [map_mul]; rfl
  have e' : (Y.act n (γ * δ)).hom = (Y.act n δ).hom ≫ (Y.act n γ).hom := by
    rw [map_mul]; rfl
  rcases c with y | p
  · exact congrArg Sum.inl (types_congr_hom (NatTrans.congr_app e' k) y).symm
  · rw [← mk_inr f p, actFun_mk, actFun_mk, actFun_mk]
    exact congrArg (mk f · _) (types_congr_hom (NatTrans.congr_app e k) _).symm

/-- The identity permutation acts trivially. -/
theorem actFun_one (n : ℕ) {k : SimplexCategoryᵒᵖ} (c : Cyl X Y n k) :
    actFun f n 1 c = c := by
  have e : (X.act n 1).hom = 𝟙 _ := by rw [map_one]; rfl
  have e' : (Y.act n 1).hom = 𝟙 _ := by rw [map_one]; rfl
  rcases c with y | p
  · exact congrArg Sum.inl (types_congr_hom (NatTrans.congr_app e' k) y)
  · rw [← mk_inr f p, actFun_mk]
    exact congrArg (mk f · _) (types_congr_hom (NatTrans.congr_app e k) _)

/-- The action of `γ` as a map of simplicial sets. -/
def actHom (n : ℕ) (γ : Equiv.Perm (Fin n)) : level f n ⟶ level f n where
  app _ := ↾(actFun f n γ)
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun c => actFun_cylMap f n γ θ c

/-- Composites of actions. -/
theorem actHom_comp (n : ℕ) (γ δ : Equiv.Perm (Fin n)) :
    actHom f n δ ≫ actHom f n γ = actHom f n (γ * δ) :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun c => actFun_mul f n γ δ c)

/-- The identity permutation acts trivially. -/
theorem actHom_one (n : ℕ) : actHom f n 1 = 𝟙 _ :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun c => actFun_one f n c)

/-- The `Σₙ`-action on `(Mf)ₙ` by automorphisms. -/
def action (n : ℕ) : Equiv.Perm (Fin n) →* Aut (level f n) where
  toFun γ := { hom := actHom f n γ, inv := actHom f n γ⁻¹
               hom_inv_id := by rw [actHom_comp, inv_mul_cancel, actHom_one]
               inv_hom_id := by rw [actHom_comp, mul_inv_cancel, actHom_one] }
  map_one' := Iso.ext (actHom_one f n)
  map_mul' γ δ := Iso.ext (actHom_comp f n γ δ).symm

/-- `σₙ : (Mf)ₙ ∧ S¹ → (Mf)ₙ₊₁`, through `Yₙ` and through `Xₙ`. -/
def σFun (n : ℕ) {k : SimplexCategoryᵒᵖ} (c : Cyl X Y n k) (s : (Δ[1] : SSet.{u}).obj k) :
    Cyl X Y (n + 1) k :=
  desc (fun y => .inl ((Y.σ n).app k (y, s))) (fun x t => mk f ((X.σ n).app k (x, s)) t) c

/-- The structure map on normal forms. -/
theorem σFun_mk (n : ℕ) {k : SimplexCategoryᵒᵖ} (x : (X.X n).obj k)
    (t s : (Δ[1] : SSet.{u}).obj k) :
    σFun f n (mk f x t) s = mk f ((X.σ n).app k (x, s)) t :=
  desc_mk f _ _ (fun x => by rw [mk_zero, hom_σ]) (fun t => by rw [σ_pt, mk_pt, σ_pt]) x t

/-- The structure map commutes with simplicial operators. -/
theorem σFun_cylMap (n : ℕ) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (c : Cyl X Y n k)
    (s : (Δ[1] : SSet.{u}).obj k) :
    σFun f n (cylMap f n θ c) ((Δ[1] : SSet.{u}).map θ s) =
      cylMap f (n + 1) θ (σFun f n c s) := by
  rcases c with y | p
  · exact congrArg Sum.inl
      (NatTrans.naturality_apply (Y.σ n) θ (pair (A := Y.X n) (B := Δ[1]) y s))
  · rw [← mk_inr f p, cylMap_mk, σFun_mk, σFun_mk, cylMap_mk]
    exact congrArg (mk f · _)
      (NatTrans.naturality_apply (X.σ n) θ (pair (A := X.X n) (B := Δ[1]) p.1.1 s))

/-- The structure map kills `(Mf)ₙ × ∂Δ[1]`. -/
theorem σFun_boundary (n : ℕ) {k : SimplexCategoryᵒᵖ} (c : Cyl X Y n k)
    (s : (∂Δ[1] : SSet.{u}).obj k) :
    σFun f n c ((∂Δ[1]).ι.app k s) = .inl (pt Y (n + 1) k) := by
  rcases c with y | p
  · exact congrArg Sum.inl (σ_boundary Y n k y s)
  · rw [← mk_inr f p, σFun_mk, σ_boundary, mk_pt]

/-- The structure map as a map of simplicial sets. -/
def σHom (n : ℕ) : level f n ⊗ Δ[1] ⟶ level f (n + 1) where
  app _ := ↾fun p => σFun f n p.1 p.2
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun p => σFun_cylMap f n θ p.1 p.2

/-- The iterated structure map on the `Yₙ` part is that of `Y`. -/
theorem iter_inl (n : ℕ) (k : SimplexCategoryᵒᵖ) (m : ℕ) :
    ∀ (y : (Y.X n).obj k) v,
      iterStructureMap (σHom f) n k m (Sum.inl y) v =
        Sum.inl (iterStructureMap Y.σ n k m y v) := by
  induction m with
  | zero => intro y v; rfl
  | succ m ih =>
    intro y v
    change σFun f (n + m) (iterStructureMap (σHom f) n k m (Sum.inl y) (Fin.init v))
      (v (Fin.last m)) = _
    rw [ih]
    rfl

/-- The iterated structure map on normal forms is that of `X`. -/
theorem iter_mk (n : ℕ) (k : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{u}).obj k) (m : ℕ) :
    ∀ (x : (X.X n).obj k) v,
      iterStructureMap (σHom f) n k m (mk f x t) v =
        mk f (iterStructureMap X.σ n k m x v) t := by
  induction m with
  | zero => intro x v; rfl
  | succ m ih =>
    intro x v
    change σFun f (n + m) (iterStructureMap (σHom f) n k m (mk f x t) (Fin.init v))
      (v (Fin.last m)) = _
    rw [ih]
    exact σFun_mk f (n + m) _ t _

/-- The iterated structure maps are equivariant. -/
theorem iter_equivariant (n m : ℕ) (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (k : SimplexCategoryᵒᵖ) (c : Cyl X Y n k) (v : Fin m → (Δ[1] : SSet.{u}).obj k) :
    iterStructureMap (σHom f) n k m (actFun f n γ c) (fun i => v (τ.symm i)) =
      actFun f (n + m) (Equiv.Perm.blockSum n m (γ, τ))
        (iterStructureMap (σHom f) n k m c v) := by
  rcases c with y | p
  · change iterStructureMap (σHom f) n k m (Sum.inl ((Y.act n γ).hom.app k y)) _ = _
    rw [iter_inl, iter_inl, Y.equivariant]
    rfl
  · rw [← mk_inr f p, actFun_mk, iter_mk, iter_mk, actFun_mk, X.equivariant]

/-- The mapping cylinder spectrum `Mf`: level `n` is the reduced mapping cylinder of
`fₙ`, based at the basepoint of `Yₙ`, with the actions and structure maps of `X` and `Y`. -/
def spectrum : SSet.SymmetricSpectrum.{u} where
  X := level f
  base n := { app k := ↾fun _ => .inl (pt Y n k)
              naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun _ =>
                congrArg Sum.inl (pt_map Y n θ).symm }
  act := action f
  act_base n γ := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun _ =>
    congrArg Sum.inl (act_pt Y n γ k))
  σ := σHom f
  σ_base n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p =>
    congrArg Sum.inl (σ_pt Y n k p.2))
  σ_boundary n := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun p =>
    σFun_boundary f n p.1 p.2)
  equivariant n m γ τ k c v := iter_equivariant f n m γ τ k c v

/-- The inclusion `g : Y → Mf` of the target. -/
def inr : Y ⟶ spectrum f where
  app n := { app k := ↾fun y => Sum.inl y }
  base _ := rfl
  act _ _ := rfl
  σ _ := rfl

/-- The cylinder map `s : X ∧ Δ[1]₊ → Mf`, `(x, t) ↦ [x, t]`. -/
def cyl : HalfSmashHom X Δ[1] (spectrum f) where
  app n := { app _ := ↾fun p => mk f p.1 p.2
             naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun p =>
               (cylMap_mk f n θ p.1 p.2).symm }
  base n := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun p =>
    mk_pt f (n := n) p.2)
  act n γ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun p =>
    (actFun_mk f n γ p.1 p.2).symm)
  σ n := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun p =>
    σFun_mk f n p.1.1 p.1.2 p.2)

section descHom

variable {Z : SSet.SymmetricSpectrum.{u}} (g : Y ⟶ Z) (s : HalfSmashHom X Δ[1] Z)
  (h : ∀ n, SSet.ι₀ ≫ s.app n = Hom.app f n ≫ Hom.app g n)

/-- The level maps `Mf → Z` induced by `g` and `s`. -/
def descFun (n : ℕ) {k : SimplexCategoryᵒᵖ} : Cyl X Y n k → (Z.X n).obj k :=
  desc (fun y => (Hom.app g n).app k y) (fun x t => (s.app n).app k (x, t))

include h in
/-- The induced map on normal forms is `s`. -/
theorem descFun_mk (n : ℕ) {k : SimplexCategoryᵒᵖ} (x : (X.X n).obj k)
    (t : (Δ[1] : SSet.{u}).obj k) : descFun g s n (mk f x t) = (s.app n).app k (x, t) :=
  desc_mk f (fun y => (Hom.app g n).app k y) (fun x t => (s.app n).app k (x, t))
    (fun x => types_congr_hom (NatTrans.congr_app (h n) k) x)
    (fun t => (types_congr_hom (NatTrans.congr_app (s.base n) k) (PUnit.unit, t)).trans
      (hom_pt g n k).symm) x t

/-- The map `Mf → Z` induced by compatible `g : Y → Z` and `s : X ∧ Δ[1]₊ → Z`. -/
def descHom : spectrum f ⟶ Z where
  app n := { app k := ↾(descFun g s n)
             naturality k k' θ := ConcreteCategory.hom_ext _ _ fun c => by
               rcases c with y | p
               · exact hom_map g n θ y
               · change descFun g s n (cylMap f n θ (Sum.inr p)) =
                   (Z.X n).map θ (descFun g s n (Sum.inr p))
                 rw [← mk_inr f p, cylMap_mk, descFun_mk f g s h, descFun_mk f g s h]
                 exact NatTrans.naturality_apply (s.app n) θ _ }
  base n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun _ => hom_pt g n k)
  act n γ := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun c => by
    rcases c with y | p
    · exact hom_act g n γ k y
    · change descFun g s n (actFun f n γ (Sum.inr p)) =
        (Z.act n γ).hom.app k (descFun g s n (Sum.inr p))
      rw [← mk_inr f p, actFun_mk, descFun_mk f g s h, descFun_mk f g s h]
      exact types_congr_hom (NatTrans.congr_app (s.act n γ) k) _)
  σ n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun q => by
    obtain ⟨c, r⟩ := q
    rcases c with y | p
    · exact hom_σ g n k y r
    · change descFun g s (n + 1) (σFun f n (Sum.inr p) r) =
        (Z.σ n).app k (descFun g s n (Sum.inr p), r)
      rw [← mk_inr f p, σFun_mk, descFun_mk f g s h, descFun_mk f g s h]
      exact (types_congr_hom (NatTrans.congr_app (s.σ n) k) ((_, _), r)).symm)

end descHom

/-- The mapping cylinder of any map `f : X → Y` of symmetric spectra (Hovey–Shipley–Smith,
Construction 3.1.7): the levelwise reduced mapping cylinder, with its pushout maps
`g : Y → Mf` and `s : X ∧ Δ[1]₊ → Mf`.
Catalogue: ht-con-mapping-cylinder-of-a-morphism-of-symmetric-spectra. -/
def mappingCylinder : MappingCylinder f where
  spectrum := spectrum f
  inr := inr f
  cyl := cyl f
  w n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => mk_zero f x)
  isPushout Z g s h := by
    refine ⟨descHom f g s h, ⟨rfl, ?_⟩, fun m hm => ?_⟩
    · exact HalfSmashHom.ext (funext fun n => NatTrans.ext (funext fun k =>
        ConcreteCategory.hom_ext _ _ fun p => descFun_mk f g s h n p.1 p.2))
    · refine Hom.ext (funext fun n => NatTrans.ext (funext fun k =>
        ConcreteCategory.hom_ext _ _ fun c => ?_))
      rcases c with y | p
      · exact types_congr_hom
          (NatTrans.congr_app (congrArg (fun φ => Hom.app φ n) hm.1) k) y
      · have e := types_congr_hom (NatTrans.congr_app
          (congrArg (fun H : HalfSmashHom X Δ[1] Z => H.app n) hm.2) k) p.1
        change (Hom.app m n).app k (Sum.inr p) = descFun g s n (Sum.inr p)
        rw [← mk_inr f p, descFun_mk f g s h]
        exact e

end SSet.SymmetricSpectrum.CylinderModel

namespace SSet.SymmetricSpectrum

/-- The mapping cylinder `S ∧ Δ[1]₊` of the identity of the simplicial sphere spectrum `S`
(Hovey–Shipley–Smith, Construction 3.1.7, at `f = id_S`): level `n` is the reduced cylinder
`Sⁿ ∧ Δ[1]₊`, with `Y = S` glued in at the vertex `0`.
Catalogue: ht-con-mapping-cylinder-of-a-morphism-of-symmetric-spectra. -/
def sphereIdCylinder_prepWitness :
    MappingCylinder (𝟙 SSet.SymmetricSpectrum.sphereSpectrum.{0}) :=
  CylinderModel.mappingCylinder _

end SSet.SymmetricSpectrum

end

namespace SSet.SymmetricSpectrum

/-- Agreement of `SSet.SymmetricSpectrum.IsInjective` with the source's definition (HSS 3.1.1,
Schwede 4.1): `E` is injective iff it has the extension property along every monomorphism that
is a level equivalence, i.e. along every level acyclic cofibration of this module.
Catalogue: ht-def-injective-symmetric-spectrum. -/
theorem isInjective_iff_extension_levelAcyclicCofibrations (E : SSet.SymmetricSpectrum.{u}) :
    IsInjective E ↔ ∀ ⦃A B : SSet.SymmetricSpectrum.{u}⦄ (i : A ⟶ B),
      levelAcyclicCofibrations i → ∀ g : A ⟶ E, ∃ h : B ⟶ E, i ≫ h = g := by
  constructor
  · intro hE A B i hi g
    obtain ⟨h₁, h₂⟩ := (MorphismProperty.inf_iff _ _ i).1 hi
    have h₁' : levelMonomorphisms i := by
      rw [← levelCofibrations_eq_levelMonomorphisms]; exact h₁
    exact hE i h₁' h₂ g
  · intro hE A B i h₁ h₂ g
    have h₁' : levelCofibrations i := by
      rw [levelCofibrations_eq_levelMonomorphisms]; exact h₁
    exact hE i ((MorphismProperty.inf_iff _ _ i).2 ⟨h₁', h₂⟩) g

end SSet.SymmetricSpectrum

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet.SymmetricSpectrum (Hom HalfSmashHom MappingCylinder iterStructureMap)

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Injective

/-- The basepoint of `Xₙ` in simplicial degree `k`. -/
def pt (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ) : (X.X n).obj k :=
  (X.base n).app k PUnit.unit

/-- The vertex `0` of `Δ[1]` as a (degenerate) `k`-simplex. -/
def zero (k : SimplexCategoryᵒᵖ) : (Δ[1] : SSet.{u}).obj k :=
  (SSet.const (X := 𝟙_ SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm 0)).app k PUnit.unit

variable {X Y : SSet.SymmetricSpectrum.{u}}

/-- A simplex of a product of simplicial sets from its two components. -/
def pair {A B : SSet.{u}} {k : SimplexCategoryᵒᵖ} (a : A.obj k) (b : B.obj k) : (A ⊗ B).obj k :=
  (a, b)

/-- Simplicial operators fix the basepoint. -/
theorem pt_map (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) {k k' : SimplexCategoryᵒᵖ}
    (θ : k ⟶ k') : (X.X n).map θ (pt X n k) = pt X n k' :=
  (NatTrans.naturality_apply (X.base n) θ PUnit.unit).symm

/-- Simplicial operators fix the vertex `0`. -/
theorem zero_map {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') :
    (Δ[1] : SSet.{u}).map θ (zero k) = zero k' :=
  (NatTrans.naturality_apply
    (SSet.const (X := 𝟙_ SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm 0)) θ PUnit.unit).symm

/-- Maps of spectra preserve basepoints. -/
theorem hom_pt (f : X ⟶ Y) (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    (Hom.app f n).app k (pt X n k) = pt Y n k :=
  types_congr_hom (NatTrans.congr_app (Hom.base f n) k) PUnit.unit

/-- Maps of spectra commute with simplicial operators. -/
theorem hom_map (f : X ⟶ Y) (n : ℕ) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (x : (X.X n).obj k) :
    (Hom.app f n).app k' ((X.X n).map θ x) = (Y.X n).map θ ((Hom.app f n).app k x) :=
  NatTrans.naturality_apply (Hom.app f n) θ x

/-- Maps of spectra are equivariant. -/
theorem hom_act (f : X ⟶ Y) (n : ℕ) (γ : Equiv.Perm (Fin n)) (k : SimplexCategoryᵒᵖ)
    (x : (X.X n).obj k) :
    (Hom.app f n).app k ((X.act n γ).hom.app k x) =
      (Y.act n γ).hom.app k ((Hom.app f n).app k x) :=
  types_congr_hom (NatTrans.congr_app (Hom.act f n γ) k) x

/-- Maps of spectra commute with the structure maps. -/
theorem hom_σ (f : X ⟶ Y) (n : ℕ) (k : SimplexCategoryᵒᵖ) (x : (X.X n).obj k)
    (s : (Δ[1] : SSet.{u}).obj k) :
    (Hom.app f (n + 1)).app k ((X.σ n).app k (x, s)) =
      (Y.σ n).app k ((Hom.app f n).app k x, s) :=
  types_congr_hom (NatTrans.congr_app (Hom.σ f n) k) (x, s)

/-- The `Σₙ`-action fixes the basepoint. -/
theorem act_pt (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) (γ : Equiv.Perm (Fin n))
    (k : SimplexCategoryᵒᵖ) : (X.act n γ).hom.app k (pt X n k) = pt X n k :=
  types_congr_hom (NatTrans.congr_app (X.act_base n γ) k) PUnit.unit

/-- The structure map sends the basepoint to the basepoint. -/
theorem σ_pt (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (s : (Δ[1] : SSet.{u}).obj k) : (X.σ n).app k (pt X n k, s) = pt X (n + 1) k :=
  types_congr_hom (NatTrans.congr_app (X.σ_base n) k) (PUnit.unit, s)

/-- The structure map kills `Xₙ × ∂Δ[1]`. -/
theorem σ_boundary (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (x : (X.X n).obj k) (s : (∂Δ[1] : SSet.{u}).obj k) :
    (X.σ n).app k (x, (∂Δ[1]).ι.app k s) = pt X (n + 1) k :=
  types_congr_hom (NatTrans.congr_app (X.σ_boundary n) k) (x, s)

variable (X Y) in
/-- The `k`-simplices of `(Mf)ₙ`: those of `Yₙ`, and the pairs `(x, t)` with `x ≠ ∗` and
`t ≠ 0`. -/
def Cyl (n : ℕ) (k : SimplexCategoryᵒᵖ) : Type u :=
  (Y.X n).obj k ⊕
    {p : (X.X n).obj k × (Δ[1] : SSet.{u}).obj k // p.1 ≠ pt X n k ∧ p.2 ≠ zero k}

variable (f : X ⟶ Y)

open Classical in
/-- The normal form of `(x, t) ∈ Xₙ × Δ[1]`: `f x` if `t = 0`, the basepoint if `x = ∗`,
else the pair itself. -/
def mk {n : ℕ} {k : SimplexCategoryᵒᵖ} (x : (X.X n).obj k) (t : (Δ[1] : SSet.{u}).obj k) :
    Cyl X Y n k :=
  if ht : t = zero k then .inl ((Hom.app f n).app k x)
  else if hx : x = pt X n k then .inl (pt Y n k) else .inr ⟨(x, t), hx, ht⟩

/-- A function out of `Cyl` from one on `Yₙ` and one on `Xₙ × Δ[1]`. -/
def desc {n : ℕ} {k : SimplexCategoryᵒᵖ} {Z : Type*} (g : (Y.X n).obj k → Z)
    (s : (X.X n).obj k → (Δ[1] : SSet.{u}).obj k → Z) : Cyl X Y n k → Z :=
  Sum.elim g fun p => s p.1.1 p.1.2

/-- A pair off the identifications is its own normal form. -/
theorem mk_inr {n : ℕ} {k : SimplexCategoryᵒᵖ}
    (p : {p : (X.X n).obj k × (Δ[1] : SSet.{u}).obj k // p.1 ≠ pt X n k ∧ p.2 ≠ zero k}) :
    mk f p.1.1 p.1.2 = .inr p := by
  obtain ⟨⟨x, t⟩, hx, ht⟩ := p
  exact (dif_neg (show ¬t = zero k from ht)).trans (dif_neg (show ¬x = pt X n k from hx))

/-- `(x, 0)` is `f x`. -/
theorem mk_zero {n : ℕ} {k : SimplexCategoryᵒᵖ} (x : (X.X n).obj k) :
    mk f x (zero k) = .inl ((Hom.app f n).app k x) :=
  dif_pos rfl

/-- `(∗, t)` is the basepoint. -/
theorem mk_pt {n : ℕ} {k : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj k) :
    mk f (pt X n k) t = .inl (pt Y n k) := by
  by_cases ht : t = zero k
  · exact (dif_pos ht).trans (congrArg Sum.inl (hom_pt f n k))
  · exact (dif_neg ht).trans (dif_pos rfl)

/-- `desc` on a normal form, when the two pieces agree on the identifications. -/
theorem desc_mk {n : ℕ} {k : SimplexCategoryᵒᵖ} {Z : Type*} (g : (Y.X n).obj k → Z)
    (s : (X.X n).obj k → (Δ[1] : SSet.{u}).obj k → Z)
    (h₀ : ∀ x, s x (zero k) = g ((Hom.app f n).app k x)) (h₁ : ∀ t, s (pt X n k) t = g (pt Y n k))
    (x : (X.X n).obj k) (t : (Δ[1] : SSet.{u}).obj k) : desc g s (mk f x t) = s x t := by
  by_cases ht : t = zero k
  · subst ht; rw [mk_zero]; exact (h₀ x).symm
  by_cases hx : x = pt X n k
  · subst hx; rw [mk_pt]; exact (h₁ t).symm
  exact (congrArg (desc g s) (mk_inr f ⟨(x, t), hx, ht⟩)).trans rfl

/-- The simplicial operators of `(Mf)ₙ`. -/
def cylMap (n : ℕ) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') : Cyl X Y n k → Cyl X Y n k' :=
  desc (fun y => .inl ((Y.X n).map θ y))
    (fun x t => mk f ((X.X n).map θ x) ((Δ[1] : SSet.{u}).map θ t))

/-- Simplicial operators act on normal forms coordinatewise. -/
theorem cylMap_mk (n : ℕ) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (x : (X.X n).obj k)
    (t : (Δ[1] : SSet.{u}).obj k) :
    cylMap f n θ (mk f x t) = mk f ((X.X n).map θ x) ((Δ[1] : SSet.{u}).map θ t) :=
  desc_mk f _ _ (fun x => by rw [zero_map, mk_zero, hom_map])
    (fun t => by rw [pt_map, mk_pt, pt_map]) x t

/-- The identity operator acts trivially. -/
theorem cylMap_id (n : ℕ) {k : SimplexCategoryᵒᵖ} (c : Cyl X Y n k) : cylMap f n (𝟙 k) c = c := by
  rcases c with y | p
  · exact congrArg Sum.inl (Functor.map_id_apply (Y.X n) k y)
  · rw [← mk_inr f p, cylMap_mk, Functor.map_id_apply, Functor.map_id_apply]

/-- The operators compose. -/
theorem cylMap_comp (n : ℕ) {k k' k'' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (θ' : k' ⟶ k'')
    (c : Cyl X Y n k) : cylMap f n (θ ≫ θ') c = cylMap f n θ' (cylMap f n θ c) := by
  rcases c with y | p
  · exact congrArg Sum.inl (Functor.map_comp_apply (Y.X n) θ θ' y)
  · rw [← mk_inr f p, cylMap_mk, cylMap_mk, cylMap_mk, Functor.map_comp_apply,
      Functor.map_comp_apply]

/-- The level `(Mf)ₙ`, the reduced mapping cylinder of `fₙ`. -/
def level (n : ℕ) : SSet.{u} where
  obj k := Cyl X Y n k
  map θ := ↾(cylMap f n θ)
  map_id _ := ConcreteCategory.hom_ext _ _ fun c => cylMap_id f n c
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun c => cylMap_comp f n θ θ' c

/-- `γ ∈ Σₙ` acting on `(Mf)ₙ`, through `Yₙ` and through `Xₙ`. -/
def actFun (n : ℕ) (γ : Equiv.Perm (Fin n)) {k : SimplexCategoryᵒᵖ} :
    Cyl X Y n k → Cyl X Y n k :=
  desc (fun y => .inl ((Y.act n γ).hom.app k y)) (fun x t => mk f ((X.act n γ).hom.app k x) t)

/-- The action on normal forms. -/
theorem actFun_mk (n : ℕ) (γ : Equiv.Perm (Fin n)) {k : SimplexCategoryᵒᵖ}
    (x : (X.X n).obj k) (t : (Δ[1] : SSet.{u}).obj k) :
    actFun f n γ (mk f x t) = mk f ((X.act n γ).hom.app k x) t :=
  desc_mk f _ _ (fun x => by rw [mk_zero, hom_act]) (fun t => by rw [act_pt, mk_pt, act_pt]) x t

/-- The action commutes with simplicial operators. -/
theorem actFun_cylMap (n : ℕ) (γ : Equiv.Perm (Fin n)) {k k' : SimplexCategoryᵒᵖ}
    (θ : k ⟶ k') (c : Cyl X Y n k) :
    actFun f n γ (cylMap f n θ c) = cylMap f n θ (actFun f n γ c) := by
  rcases c with y | p
  · exact congrArg Sum.inl (NatTrans.naturality_apply (Y.act n γ).hom θ y)
  · rw [← mk_inr f p, cylMap_mk, actFun_mk, actFun_mk, cylMap_mk, NatTrans.naturality_apply]

/-- The action is a left action. -/
theorem actFun_mul (n : ℕ) (γ δ : Equiv.Perm (Fin n)) {k : SimplexCategoryᵒᵖ}
    (c : Cyl X Y n k) : actFun f n γ (actFun f n δ c) = actFun f n (γ * δ) c := by
  have e : (X.act n (γ * δ)).hom = (X.act n δ).hom ≫ (X.act n γ).hom := by
    rw [map_mul]; rfl
  have e' : (Y.act n (γ * δ)).hom = (Y.act n δ).hom ≫ (Y.act n γ).hom := by
    rw [map_mul]; rfl
  rcases c with y | p
  · exact congrArg Sum.inl (types_congr_hom (NatTrans.congr_app e' k) y).symm
  · rw [← mk_inr f p, actFun_mk, actFun_mk, actFun_mk]
    exact congrArg (mk f · _) (types_congr_hom (NatTrans.congr_app e k) _).symm

/-- The identity permutation acts trivially. -/
theorem actFun_one (n : ℕ) {k : SimplexCategoryᵒᵖ} (c : Cyl X Y n k) : actFun f n 1 c = c := by
  have e : (X.act n 1).hom = 𝟙 _ := by rw [map_one]; rfl
  have e' : (Y.act n 1).hom = 𝟙 _ := by rw [map_one]; rfl
  rcases c with y | p
  · exact congrArg Sum.inl (types_congr_hom (NatTrans.congr_app e' k) y)
  · rw [← mk_inr f p, actFun_mk]
    exact congrArg (mk f · _) (types_congr_hom (NatTrans.congr_app e k) _)

/-- The action of `γ` as a map of simplicial sets. -/
def actHom (n : ℕ) (γ : Equiv.Perm (Fin n)) : level f n ⟶ level f n where
  app _ := ↾(actFun f n γ)
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun c => actFun_cylMap f n γ θ c

/-- Composites of actions. -/
theorem actHom_comp (n : ℕ) (γ δ : Equiv.Perm (Fin n)) :
    actHom f n δ ≫ actHom f n γ = actHom f n (γ * δ) :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun c => actFun_mul f n γ δ c)

/-- The identity permutation acts trivially. -/
theorem actHom_one (n : ℕ) : actHom f n 1 = 𝟙 _ :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun c => actFun_one f n c)

/-- The `Σₙ`-action on `(Mf)ₙ` by automorphisms. -/
def action (n : ℕ) : Equiv.Perm (Fin n) →* Aut (level f n) where
  toFun γ := { hom := actHom f n γ, inv := actHom f n γ⁻¹
               hom_inv_id := by rw [actHom_comp, inv_mul_cancel, actHom_one]
               inv_hom_id := by rw [actHom_comp, mul_inv_cancel, actHom_one] }
  map_one' := Iso.ext (actHom_one f n)
  map_mul' γ δ := Iso.ext (actHom_comp f n γ δ).symm

/-- `σₙ : (Mf)ₙ ∧ S¹ → (Mf)ₙ₊₁`, through `Yₙ` and through `Xₙ`. -/
def σFun (n : ℕ) {k : SimplexCategoryᵒᵖ} (c : Cyl X Y n k) (s : (Δ[1] : SSet.{u}).obj k) :
    Cyl X Y (n + 1) k :=
  desc (fun y => .inl ((Y.σ n).app k (y, s))) (fun x t => mk f ((X.σ n).app k (x, s)) t) c

/-- The structure map on normal forms. -/
theorem σFun_mk (n : ℕ) {k : SimplexCategoryᵒᵖ} (x : (X.X n).obj k)
    (t s : (Δ[1] : SSet.{u}).obj k) :
    σFun f n (mk f x t) s = mk f ((X.σ n).app k (x, s)) t :=
  desc_mk f _ _ (fun x => by rw [mk_zero, hom_σ]) (fun t => by rw [σ_pt, mk_pt, σ_pt]) x t

/-- The structure map commutes with simplicial operators. -/
theorem σFun_cylMap (n : ℕ) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (c : Cyl X Y n k)
    (s : (Δ[1] : SSet.{u}).obj k) :
    σFun f n (cylMap f n θ c) ((Δ[1] : SSet.{u}).map θ s) = cylMap f (n + 1) θ (σFun f n c s) := by
  rcases c with y | p
  · exact congrArg Sum.inl
      (NatTrans.naturality_apply (Y.σ n) θ (pair (A := Y.X n) (B := Δ[1]) y s))
  · rw [← mk_inr f p, cylMap_mk, σFun_mk, σFun_mk, cylMap_mk]
    exact congrArg (mk f · _)
      (NatTrans.naturality_apply (X.σ n) θ (pair (A := X.X n) (B := Δ[1]) p.1.1 s))

/-- The structure map kills `(Mf)ₙ × ∂Δ[1]`. -/
theorem σFun_boundary (n : ℕ) {k : SimplexCategoryᵒᵖ} (c : Cyl X Y n k)
    (s : (∂Δ[1] : SSet.{u}).obj k) : σFun f n c ((∂Δ[1]).ι.app k s) = .inl (pt Y (n + 1) k) := by
  rcases c with y | p
  · exact congrArg Sum.inl (σ_boundary Y n k y s)
  · rw [← mk_inr f p, σFun_mk, σ_boundary, mk_pt]

/-- The structure map as a map of simplicial sets. -/
def σHom (n : ℕ) : level f n ⊗ Δ[1] ⟶ level f (n + 1) where
  app _ := ↾fun p => σFun f n p.1 p.2
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun p => σFun_cylMap f n θ p.1 p.2

/-- The iterated structure map on the `Yₙ` part is that of `Y`. -/
theorem iter_inl (n : ℕ) (k : SimplexCategoryᵒᵖ) (m : ℕ) :
    ∀ (y : (Y.X n).obj k) v,
      iterStructureMap (σHom f) n k m (Sum.inl y) v = Sum.inl (iterStructureMap Y.σ n k m y v) := by
  induction m with
  | zero => intro y v; rfl
  | succ m ih =>
    intro y v
    change σFun f (n + m) (iterStructureMap (σHom f) n k m (Sum.inl y) (Fin.init v))
      (v (Fin.last m)) = _
    rw [ih]
    rfl

/-- The iterated structure map on normal forms is that of `X`. -/
theorem iter_mk (n : ℕ) (k : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{u}).obj k) (m : ℕ) :
    ∀ (x : (X.X n).obj k) v,
      iterStructureMap (σHom f) n k m (mk f x t) v = mk f (iterStructureMap X.σ n k m x v) t := by
  induction m with
  | zero => intro x v; rfl
  | succ m ih =>
    intro x v
    change σFun f (n + m) (iterStructureMap (σHom f) n k m (mk f x t) (Fin.init v))
      (v (Fin.last m)) = _
    rw [ih]
    exact σFun_mk f (n + m) _ t _

/-- The iterated structure maps are equivariant. -/
theorem iter_equivariant (n m : ℕ) (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (k : SimplexCategoryᵒᵖ) (c : Cyl X Y n k) (v : Fin m → (Δ[1] : SSet.{u}).obj k) :
    iterStructureMap (σHom f) n k m (actFun f n γ c) (fun i => v (τ.symm i)) =
      actFun f (n + m) (Equiv.Perm.blockSum n m (γ, τ)) (iterStructureMap (σHom f) n k m c v) := by
  rcases c with y | p
  · change iterStructureMap (σHom f) n k m (Sum.inl ((Y.act n γ).hom.app k y)) _ = _
    rw [iter_inl, iter_inl, Y.equivariant]
    rfl
  · rw [← mk_inr f p, actFun_mk, iter_mk, iter_mk, actFun_mk, X.equivariant]

/-- The mapping cylinder spectrum `Mf`: level `n` is the reduced mapping cylinder of `fₙ`, based
at the basepoint of `Yₙ`, with the actions and structure maps of `X` and `Y` on the two parts. -/
def spectrum : SSet.SymmetricSpectrum.{u} where
  X := level f
  base n := { app k := ↾fun _ => .inl (pt Y n k)
              naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun _ =>
                congrArg Sum.inl (pt_map Y n θ).symm }
  act := action f
  act_base n γ := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun _ =>
    congrArg Sum.inl (act_pt Y n γ k))
  σ := σHom f
  σ_base n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p =>
    congrArg Sum.inl (σ_pt Y n k p.2))
  σ_boundary n := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun p =>
    σFun_boundary f n p.1 p.2)
  equivariant n m γ τ k c v := iter_equivariant f n m γ τ k c v

/-- The inclusion `g : Y → Mf` of the target. -/
def inr : Y ⟶ spectrum f where
  app n := { app k := ↾fun y => Sum.inl y }
  base _ := rfl
  act _ _ := rfl
  σ _ := rfl

/-- The cylinder map `s : X ∧ Δ[1]₊ → Mf`, `(x, t) ↦ [x, t]`. -/
def cyl : HalfSmashHom X Δ[1] (spectrum f) where
  app n := { app _ := ↾fun p => mk f p.1 p.2
             naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun p =>
               (cylMap_mk f n θ p.1 p.2).symm }
  base n := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun p =>
    mk_pt f (n := n) p.2)
  act n γ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun p =>
    (actFun_mk f n γ p.1 p.2).symm)
  σ n := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun p =>
    σFun_mk f n p.1.1 p.1.2 p.2)

section descHom

variable {Z : SSet.SymmetricSpectrum.{u}} (g : Y ⟶ Z) (s : HalfSmashHom X Δ[1] Z)
  (h : ∀ n, SSet.ι₀ ≫ s.app n = Hom.app f n ≫ Hom.app g n)

/-- The level maps `Mf → Z` induced by `g` and `s`. -/
def descFun (n : ℕ) {k : SimplexCategoryᵒᵖ} : Cyl X Y n k → (Z.X n).obj k :=
  desc (fun y => (Hom.app g n).app k y) (fun x t => (s.app n).app k (x, t))

include h in
/-- The induced map on normal forms is `s`. -/
theorem descFun_mk (n : ℕ) {k : SimplexCategoryᵒᵖ} (x : (X.X n).obj k)
    (t : (Δ[1] : SSet.{u}).obj k) : descFun g s n (mk f x t) = (s.app n).app k (x, t) :=
  desc_mk f (fun y => (Hom.app g n).app k y) (fun x t => (s.app n).app k (x, t))
    (fun x => types_congr_hom (NatTrans.congr_app (h n) k) x)
    (fun t => (types_congr_hom (NatTrans.congr_app (s.base n) k) (PUnit.unit, t)).trans
      (hom_pt g n k).symm) x t

/-- The map `Mf → Z` induced by compatible `g : Y → Z` and `s : X ∧ Δ[1]₊ → Z`. -/
def descHom : spectrum f ⟶ Z where
  app n := { app k := ↾(descFun g s n)
             naturality k k' θ := ConcreteCategory.hom_ext _ _ fun c => by
               rcases c with y | p
               · exact hom_map g n θ y
               · change descFun g s n (cylMap f n θ (Sum.inr p)) =
                   (Z.X n).map θ (descFun g s n (Sum.inr p))
                 rw [← mk_inr f p, cylMap_mk, descFun_mk f g s h, descFun_mk f g s h]
                 exact NatTrans.naturality_apply (s.app n) θ _ }
  base n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun _ => hom_pt g n k)
  act n γ := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun c => by
    rcases c with y | p
    · exact hom_act g n γ k y
    · change descFun g s n (actFun f n γ (Sum.inr p)) =
        (Z.act n γ).hom.app k (descFun g s n (Sum.inr p))
      rw [← mk_inr f p, actFun_mk, descFun_mk f g s h, descFun_mk f g s h]
      exact types_congr_hom (NatTrans.congr_app (s.act n γ) k) _)
  σ n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun q => by
    obtain ⟨c, r⟩ := q
    rcases c with y | p
    · exact hom_σ g n k y r
    · change descFun g s (n + 1) (σFun f n (Sum.inr p) r) =
        (Z.σ n).app k (descFun g s n (Sum.inr p), r)
      rw [← mk_inr f p, σFun_mk, descFun_mk f g s h, descFun_mk f g s h]
      exact (types_congr_hom (NatTrans.congr_app (s.σ n) k) ((_, _), r)).symm)

end descHom

/-- The mapping cylinder of any map `f : X → Y` of symmetric spectra (Hovey–Shipley–Smith,
Construction 3.1.7): the levelwise reduced mapping cylinder, with its pushout maps
`g : Y → Mf` and `s : X ∧ Δ[1]₊ → Mf`. -/
def mappingCylinder : MappingCylinder f where
  spectrum := spectrum f
  inr := inr f
  cyl := cyl f
  w n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => mk_zero f x)
  isPushout Z g s h := by
    refine ⟨descHom f g s h, ⟨rfl, ?_⟩, fun m hm => ?_⟩
    · exact HalfSmashHom.ext (funext fun n => NatTrans.ext (funext fun k =>
        ConcreteCategory.hom_ext _ _ fun p => descFun_mk f g s h n p.1 p.2))
    · refine Hom.ext (funext fun n => NatTrans.ext (funext fun k =>
        ConcreteCategory.hom_ext _ _ fun c => ?_))
      rcases c with y | p
      · exact types_congr_hom
          (NatTrans.congr_app (congrArg (fun φ => Hom.app φ n) hm.1) k) y
      · have e := types_congr_hom (NatTrans.congr_app
          (congrArg (fun H : HalfSmashHom X Δ[1] Z => H.app n) hm.2) k) p.1
        change (Hom.app m n).app k (Sum.inr p) = descFun g s n (Sum.inr p)
        rw [← mk_inr f p, descFun_mk f g s h]
        exact e

/-- The mapping cylinder `S ∧ Δ[1]₊` of the identity of the simplicial sphere spectrum `S`
(Hovey–Shipley–Smith, Construction 3.1.7, at `f = id_S`): level `n` is the reduced cylinder
`Sⁿ ∧ Δ[1]₊`. -/
def sphereIdCylinder : MappingCylinder (𝟙 SSet.SymmetricSpectrum.sphereSpectrum.{0}) :=
  mappingCylinder _

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Injective
