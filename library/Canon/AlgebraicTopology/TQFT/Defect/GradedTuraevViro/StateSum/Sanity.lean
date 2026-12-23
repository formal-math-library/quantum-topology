import Canon.AlgebraicTopology.TQFT.Defect.GradedTuraevViro.StateSum
import Canon.AlgebraicTopology.TQFT.Defect.GradedTuraevViro.StateSum.Witnesses.ClosedSurfaces
import Canon.AlgebraicTopology.TQFT.Defect.GradedTuraevViro.StateSum.Witnesses.SquareTorus

/-!
# Tests of the state sum

The cylinder, the state space, realisations of a skeleton, dual bases of the spaces of edges, and
bordisms without a fine stratification.
-/

namespace GradedTuraevViro

open CategoryTheory MonoidalCategory PivotalCategory
open scoped TensorProduct DirectSum

/-! ### Dual bases -/

open GradedLines in
open scoped SkeletalVecG in
/-- Not every two bases of the spaces at the ends of an edge are dual to each other. -/
theorem not_forall_dual : ¬ ∀ {k : Type} [Field k] {C : Type} [Category.{0} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [LeftRigidCategory C] [PivotalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsSphericalFusion C k] {G : Type} [Group G]
    {ι : Type} [Finite ι] (A : SphericalFusionGrading k C G ι) {R κ : Type} (c : R → ι)
    (w : List (R × Bool)) (b : Module.Basis κ k (edgeSpace A c w))
    (b' : Module.Basis κ k (edgeSpace A c (FreeGroup.invRev w))), ∃ d : EdgeDualBases A c w,
      Set.range d.basis = Set.range b ∧ Set.range d.dual = Set.range b' := fun h => by
  let c : Empty → Unit := Empty.elim
  have h0 : wordSum c [] = 0 := rfl
  let b : ∀ t : ℚˣ, Module.Basis Unit ℚ (edgeSpace (grading Unit ℚ) c []) := fun t =>
    (Module.Basis.singleton Unit ℚ).map ((LinearEquiv.smulOfUnit t).trans (edgeEquiv h0).symm)
  have hb : ∀ t x, x ∈ Set.range (b t) → edgeVal ℚ c [] x = t := by
    rintro t _ ⟨_, rfl⟩
    have h1 := (edgeEquiv (k := ℚ) h0).apply_symm_apply (t • (1 : ℚ))
    refine Eq.trans ?_ (h1.trans (mul_one _))
    rw [Module.Basis.map_apply, Module.Basis.singleton_apply]
    rfl
  obtain ⟨d, h1, h2⟩ := h (grading Unit ℚ) c [] (b 1) (b (Units.mk0 2 two_ne_zero))
  have u := (nonempty_unique_index d h0).some
  have h3 := edgeVal_mul_edgeVal d default
  have h4 : edgeVal ℚ c (FreeGroup.invRev []) (d.dual default) = 2 :=
    hb _ _ (h2.le (Set.mem_range_self _))
  rw [hb 1 _ (h1.le (Set.mem_range_self _)), h4] at h3
  norm_num at h3

/-! ### Realisations -/

/-- A decorated surface determines the labels of the lines of its skeleton. -/
theorem label_unique {G Y : Type*} [Group G] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] {S S' : SurfaceSkeleton G}
    {s : OrientedStratification (fun j => (DefectData₃.ofGroup G).labels (j + 1))
      (EuclideanSpace ℝ (Fin 2)) Y} (r : S.Realisation s) (r' : S'.Realisation s) {e : S.Line}
    {e' : S'.Line} (h : r.line e = r'.line e') : S.label e = S'.label e' := by
  obtain ⟨x, hx, hs⟩ := (r.line e).2
  have hx' : x ∈ (r.line e : Set Y) := hs ▸ mem_connectedComponentIn rfl
  have h1 := (r.label_eq e x hx').symm.trans (r'.label_eq e' x (h ▸ hx'))
  exact eq_of_heq (Sigma.mk.inj h1).2

/-- A decorated surface determines the number of faces of its skeleton. -/
theorem faces_unique {G Y : Type*} [Group G] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] {S S' : SurfaceSkeleton G}
    {s : OrientedStratification (fun j => (DefectData₃.ofGroup G).labels (j + 1))
      (EuclideanSpace ℝ (Fin 2)) Y} (r : S.Realisation s) (r' : S'.Realisation s) :
    S.faces = S'.faces :=
  r.faces_eq.trans r'.faces_eq.symm

/-- The torus with two circles labelled by commuting elements `g` and `h` realises a skeleton that
cuts it into a disc, and the labels of every skeleton that it realises are `g` and `h`. -/
theorem realisation_squareTorus {G : Type} [Group G] {g h : G} (hgh : Commute g h) :
    (∃ S : SurfaceSkeleton G, S.IsFine ∧ Nonempty (S.Realisation (SquareTorus.strata hgh))) ∧
      ∀ S : SurfaceSkeleton G, S.Realisation (SquareTorus.strata hgh) →
        Set.range S.label = {g, h} := by
  refine ⟨⟨_, SquareTorus.isFine_skeleton g h, ⟨SquareTorus.realisation hgh⟩⟩, fun S r => ?_⟩
  let r' := SquareTorus.realisation hgh
  have h1 : ∀ e, S.label e = ![g, h] (r'.line.symm (r.line e)) := fun e =>
    label_unique r r' (r'.line.apply_symm_apply _).symm
  have h2 : ∀ i, S.label (r.line.symm (r'.line i)) = ![g, h] i := fun i =>
    label_unique r r' (r.line.apply_symm_apply _)
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨e, rfl⟩
    rw [h1]
    generalize r'.line.symm (r.line e) = i
    exact (show ∀ i : Fin 2, ![g, h] i ∈ ({g, h} : Set G) from
      Fin.forall_fin_two.mpr ⟨Or.inl rfl, Or.inr rfl⟩) i
  · rintro _ (rfl | rfl)
    exacts [⟨_, h2 (0 : Fin 2)⟩, ⟨_, h2 (1 : Fin 2)⟩]

/-! ### The cylinder -/

section Cylinder

variable {G : Type*} (S : SurfaceSkeleton G)

/-- A circle without a vertex does not cut a surface into discs. -/
theorem not_isFine_circle [IsEmpty S.Vertex] (e : S.Line) : ¬ S.IsFine :=
  fun h => isEmptyElim (h.lineEnd (e, true)).1

variable [Group G] [∀ ν, NeZero (S.word ν).length] (hS : S.IsFine)

/-- No sheet of the cylinder meets both ends. -/
theorem bd_ne_bd (e e' : S.Line) : (S.cylinder hS).bd₀ e ≠ (S.cylinder hS).bd₁ e' :=
  fun h => Bool.noConfusion (congrArg Prod.snd (Sum.inl.inj h))

/-- The strata of the interior of the cylinder have the Euler characteristic of `Σ × (0, 1)`. Each
vertex of the middle level lies on two vertical edges. -/
theorem euler_cylinder : (Nat.card (S.cylinder hS).Vert : ℤ) -
    (Nat.card (S.cylinder hS).IEdge + 2 * Nat.card S.Vertex : ℕ) + Nat.card S.CylinderSheet -
      (S.cylinder hS).bulk = -((Nat.card S.Vertex : ℤ) - Nat.card S.Line + S.faces) := by
  have h₁ : Nat.card (S.cylinder hS).Vert = Nat.card S.Vertex := rfl
  have h₂ : Nat.card (S.cylinder hS).IEdge = Nat.card S.Line := rfl
  have h₃ : (S.cylinder hS).bulk = 2 * S.faces := rfl
  rw [h₁, h₂, h₃, Nat.card_sum, Nat.card_prod, hS.2, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool]
  push_cast
  ring

end Cylinder

section

variable {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [LeftRigidCategory C] [PivotalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsSphericalFusion C k] {G : Type*} [Group G] {ι : Type*} [Finite ι]
  (A : SphericalFusionGrading k C G ι)

omit [LeftRigidCategory C] [PivotalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsSphericalFusion C k] [Finite ι] in
/-- Any two colourings of the ends extend to the cylinder. -/
theorem exists_coloring (S : SurfaceSkeleton G) [∀ ν, NeZero (S.word ν).length] (hS : S.IsFine)
    {i : ι} (hi : A.deg i = 1) (c₀ c₁ : labelColoring A S.label) :
    ∃ c : labelColoring A (S.cylinder hS).label,
      c.1 ∘ (S.cylinder hS).bd₀ = c₀.1 ∧ c.1 ∘ (S.cylinder hS).bd₁ = c₁.1 := by
  refine ⟨⟨Sum.elim (fun a => cond a.2 (c₁.1 a.1) (c₀.1 a.1)) fun _ => i, ?_⟩, rfl, rfl⟩
  rintro (⟨e, _ | _⟩ | f)
  exacts [c₀.2 e, c₁.2 e, hi]

/-! ### The state space -/

omit [Finite ι] in
theorem stateSum_of_isEmpty (S : SurfaceSkeleton G) [∀ ν, NeZero (S.word ν).length]
    (hS : S.IsFine) [IsEmpty S.Line] [IsEmpty S.Vertex] (E : RTEvaluation C k fun X => pivot X)
    (c₀ c₁ db d₀ d₁) (α₀ : ∀ β, (d₀ β).index) (α₁ : ∀ β, (d₁ β).index) :
    (S.cylinder hS).stateSum A E c₀ c₁ db d₀ d₁
      ((⨂ₜ[k] β, (d₀ β).basis (α₀ β)) ⊗ₜ (⨂ₜ[k] β, (d₁ β).dual (α₁ β))) = 1 := by
  classical
  have hF : IsEmpty S.Face := inferInstanceAs (IsEmpty (Quot _))
  have hb : (S.cylinder hS).bulk = 0 := by
    change 2 * S.faces = 0
    rw [hS.2, Nat.card_of_isEmpty]
  have : IsEmpty (S.cylinder hS).Vert := ‹IsEmpty S.Vertex›
  have : IsEmpty (S.cylinder hS).IEdge := ‹IsEmpty S.Line›
  have h : (⨂ₜ[k] β, (d₀ β).basis (α₀ β)) ⊗ₜ[k] (⨂ₜ[k] β, (d₁ β).dual (α₁ β)) =
    ((Basis.piTensorProduct fun β => (d₀ β).basis).tensorProduct
      (Basis.piTensorProduct fun β => (d₁ β).dual)) (α₀, α₁) := by
    rw [Module.Basis.tensorProduct_apply, Basis.piTensorProduct_apply, Basis.piTensorProduct_apply]
  have u : Unique {c : S.CylinderSheet → ι // (∀ r, A.deg (c r) = (S.cylinder hS).label r) ∧
      c ∘ (S.cylinder hS).bd₀ = c₀.1 ∧ c ∘ (S.cylinder hS).bd₁ = c₁.1} :=
    { default := ⟨isEmptyElim, isEmptyElim, funext isEmptyElim, funext isEmptyElim⟩
      uniq := fun c => Subtype.ext (funext isEmptyElim) }
  rw [StateSumDatum.stateSum, h, Module.Basis.constr_basis, hb, Nat.cast_zero, neg_zero, zpow_zero,
    one_mul, finsum_unique, finprod_of_isEmpty, one_mul, StateSumDatum.amplitude, finsum_unique,
    finprod_of_isEmpty]

omit [Finite ι] in
/-- The state space of the empty surface is `H(∅)`, which is the ground field. -/
theorem stateSpace_of_isEmpty (S : SurfaceSkeleton G) [∀ ν, NeZero (S.word ν).length]
    (hS : S.IsFine) [IsEmpty S.Line] [IsEmpty S.Vertex] (E : RTEvaluation C k fun X => pivot X)
    (db d) : stateSpace A S hS E db d = ⊤ := by
  classical
  have hF : IsEmpty S.Face := inferInstanceAs (IsEmpty (Quot _))
  let c₀ : labelColoring A S.label := ⟨isEmptyElim, isEmptyElim⟩
  have hc : ∀ c, c = c₀ := fun c => Subtype.ext (funext isEmptyElim)
  have h : ∀ c, (S.cylinder hS).coloredMap A E c c db (d c) (d c) = LinearMap.id := fun c => by
    refine (Basis.piTensorProduct fun β => (d c β).basis).ext fun α₀ => ?_
    rw [StateSumDatum.coloredMap, Module.Basis.constr_basis, hS.2, Nat.card_of_isEmpty, pow_zero,
      finprod_of_isEmpty, div_one, one_smul, finsum_unique, stateSum_of_isEmpty, one_smul,
      Basis.piTensorProduct_apply, LinearMap.id_apply]
    exact congrArg _ (funext isEmptyElim)
  refine LinearMap.range_eq_top.mpr fun x => ⟨x, ?_⟩
  rw [StateSumDatum.linearMap, finsum_eq_single _ (c₀, c₀) fun c h =>
    absurd (Prod.ext (hc c.1) (hc c.2)) h, h]
  refine DirectSum.ext_component k fun c => ?_
  obtain rfl := hc c
  simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.component.lof_self]

end

namespace GradedLines

open SkeletalVecG
open scoped SkeletalVecG

variable {Γ : Type} [AddCommGroup Γ] [Finite Γ] {k : Type} [Field k]

theorem component_sum_sphereVector (c : labelColoring (grading Γ k) sphere.label) :
    DirectSum.component k _ (fun c : labelColoring (grading Γ k) sphere.label =>
      boundarySpace (grading Γ k) sphere c.1) c (∑ᶠ c, sphereVector k c) =
        ones k (wordSum_sphere c.1) := by
  classical
  have := Fintype.ofFinite (labelColoring (grading Γ k) sphere.label)
  rw [finsum_eq_sum_of_fintype, map_sum, Finset.sum_eq_single c, sphereVector,
    DirectSum.component.lof_self]
  · intro c' _ hc
    rw [sphereVector, DirectSum.component.of, dif_neg hc]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem sphereVector_notMem [CharZero k] [Nontrivial Γ] (db d)
    (c : labelColoring (grading Γ k) sphere.label) : sphereVector k c ∉
      stateSpace (grading Γ k) sphere sphere_isFine (evaluation Γ k) db d := fun h => by
  classical
  rw [stateSpace_sphere, Submodule.mem_span_singleton] at h
  obtain ⟨t, ht⟩ := h
  obtain ⟨g, hg⟩ := exists_ne (c.1 ())
  have hc : c ≠ sphereColoring k g := fun h => hg (congrArg (fun c => c.1 ()) h).symm
  have h1 := congrArg (DirectSum.component k _ (fun c : labelColoring (grading Γ k) sphere.label =>
    boundarySpace (grading Γ k) sphere c.1) (sphereColoring k g)) ht
  rw [map_smul, component_sum_sphereVector, sphereVector, DirectSum.component.of,
    dif_neg hc] at h1
  obtain rfl : t = 0 := (smul_eq_zero.mp h1).resolve_right (ones_ne_zero _)
  have h2 := congrArg (DirectSum.component k _ (fun c : labelColoring (grading Γ k) sphere.label =>
    boundarySpace (grading Γ k) sphere c.1) c) ht
  rw [zero_smul, map_zero, sphereVector, DirectSum.component.lof_self] at h2
  exact ones_ne_zero _ h2.symm

/-- For the lines graded by a group of order two, the state space of the sphere is a line and that
of the torus has dimension four. -/
theorem finrank_stateSpace_zmod_two (db d db' d') :
    Module.finrank ℚ (stateSpace (grading (ZMod 2) ℚ) sphere sphere_isFine
      (evaluation (ZMod 2) ℚ) db d) = 1 ∧
    Module.finrank ℚ (stateSpace (grading (ZMod 2) ℚ) torus torus_isFine
      (evaluation (ZMod 2) ℚ) db' d') = 4 :=
  ⟨finrank_stateSpace_sphere db d, (finrank_stateSpace_torus db' d').trans
    (congrArg (· ^ 2) (Nat.card_zmod 2))⟩

end GradedLines

open GradedLines in
open scoped Classical SkeletalVecG in
/-- The state space is not the sum of its parts in the summands `H_c(Σ)`: the cylinder mixes the
colourings. The example is the sphere, for the lines graded by a group of order two. -/
theorem stateSpace_mixes_colors : ¬ ∀ {k : Type} [Field k] {C : Type} [Category.{0} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [LeftRigidCategory C] [PivotalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsSphericalFusion C k] {G : Type} [Group G]
    {ι : Type} [Finite ι] (A : SphericalFusionGrading k C G ι) (S : SurfaceSkeleton G)
    [∀ ν, NeZero (S.word ν).length] (hS : S.IsFine) (E : RTEvaluation C k fun X => pivot X)
    (db d), ∀ x ∈ stateSpace A S hS E db d, ∀ c, DirectSum.lof k _ (fun c :
      labelColoring A S.label => boundarySpace A S c.1) c (DirectSum.component k _ (fun c :
        labelColoring A S.label => boundarySpace A S c.1) c x) ∈ stateSpace A S hS E db d :=
  fun h => by
    let db := fun (c : sphere.CylinderSheet → ZMod 2) e =>
      dualBases ℚ c ((sphere.cylinder sphere_isFine).edgeWord e)
    let d := fun (c : labelColoring (grading (ZMod 2) ℚ) sphere.label) β =>
      dualBases ℚ c.1 (sphere.word β)
    let c := sphereColoring ℚ (0 : ZMod 2)
    have h1 := h (grading (ZMod 2) ℚ) sphere sphere_isFine (evaluation (ZMod 2) ℚ) db d _
      ((stateSpace_sphere db d).ge (Submodule.mem_span_singleton_self _)) c
    rw [component_sum_sphereVector] at h1
    exact sphereVector_notMem db d c h1

/-! ### Bordisms without a fine stratification -/

section TrivDatum

variable {G : Type*} [Group G] {R : Type} [Finite R] (T : TrivDatum G R)

/-- At least one surface ends on each line. -/
theorem word_ne_nil (e : T.OpenEdge) : T.word e ≠ [] := fun h =>
  (T.word_mem e).1 (by rw [h]; rfl)

theorem loopWord_ne_nil (f : T.ClosedEdge) : T.loopWord f ≠ [] := fun h =>
  (T.loopWord_mem f).1 (by rw [h]; rfl)

/-- The two ends of a line meet equally many lines of the boundary. -/
theorem length_endWord (e : T.OpenEdge) :
    (T.endWord (e, true)).length = (T.endWord (e, false)).length := by
  have h1 := congrArg List.length (T.endWord_true e)
  have h2 := congrArg List.length (T.endWord_false e)
  rw [List.length_map] at h1 h2
  rw [h1, h2, FreeGroup.invRev_length]

end TrivDatum

namespace GradedLines

open SkeletalVecG
open scoped SkeletalVecG

/-- A closed manifold with one closed line, at which two sheets of one surface meet. -/
def loopDatum : TrivDatum Unit Unit where
  label _ := ()
  Bd := Empty
  bd := ⟨Empty.elim, fun b => b.elim⟩
  BdLine := Empty
  bdLine := Empty.elim
  bdLine_surjective b := b.elim
  OpenEdge := Empty
  ClosedEdge := Unit
  word := Empty.elim
  endWord p := p.1.elim
  endWord_true e := e.elim
  endWord_false e := e.elim
  loopWord _ := [((), true), ((), false)]
  word_mem e := e.elim
  loopWord_mem _ := ⟨fun h => two_ne_zero (congrArg Cycle.length h), _, rfl, rfl⟩
  side p := p.1.elim

variable {Γ : Type} [AddCommGroup Γ] [Finite Γ] {k : Type} [Field k]

instance : IsEmpty loopDatum.OpenEdge := inferInstanceAs (IsEmpty Empty)

/-- The invariant of `loopDatum` is the number of colours. -/
theorem vector_loopDatum (db) (c₀ : labelColoring (grading Γ k)
      (loopDatum.label ∘ loopDatum.bd ∘ loopDatum.bdLine)) :
    DirectSum.component k _ (fun c : labelColoring (grading Γ k)
      (loopDatum.label ∘ loopDatum.bd ∘ loopDatum.bdLine) => ⨂[k] p : loopDatum.OpenEdge × Bool,
        edgeSpace (grading Γ k) c.1 (loopDatum.endWord p)) c₀ (loopDatum.vector (grading Γ k) db) =
      (Nat.card Γ : k) • ⨂ₜ[k] p, isEmptyElim p := by
  classical
  have := Fintype.ofFinite (labelColoring (grading Γ k) loopDatum.label)
  have h : ∀ c : labelColoring (grading Γ k) loopDatum.label, DirectSum.component k _
      (fun c : labelColoring (grading Γ k) (loopDatum.label ∘ loopDatum.bd ∘ loopDatum.bdLine) =>
        ⨂[k] p : loopDatum.OpenEdge × Bool, edgeSpace (grading Γ k) c.1 (loopDatum.endWord p)) c₀
      (DirectSum.lof k _ (fun c : labelColoring (grading Γ k)
        (loopDatum.label ∘ loopDatum.bd ∘ loopDatum.bdLine) => ⨂[k] p : loopDatum.OpenEdge × Bool,
          edgeSpace (grading Γ k) c.1 (loopDatum.endWord p))
        (loopDatum.restrictLine (grading Γ k) (loopDatum.restrict (grading Γ k) c))
        ((∏ᶠ f, (Module.finrank k (edgeSpace (grading Γ k) c.1 (loopDatum.loopWord f)) : k)) •
          ∑ᶠ α : (∀ e, (db (loopDatum.restrict (grading Γ k) c) e).index),
            ⨂ₜ[k] p, loopDatum.endVector (grading Γ k) (db _) α p)) =
        ⨂ₜ[k] p, isEmptyElim p := fun c => by
    obtain rfl : loopDatum.restrictLine (grading Γ k) (loopDatum.restrict (grading Γ k) c) = c₀ :=
      Subtype.ext (funext fun l => Empty.elim l)
    have h0 : ∀ f, wordSum c.1 (loopDatum.loopWord f) = 0 := fun f => by
      change c.1 () + (-c.1 () + 0) = 0
      rw [add_zero, add_neg_cancel]
    have h1 : ∏ᶠ f, (Module.finrank k (edgeSpace (grading Γ k) c.1 (loopDatum.loopWord f)) : k) =
        1 := finprod_eq_one_of_forall_eq_one fun f => by
      rw [(edgeEquiv (h0 f)).finrank_eq, Module.finrank_self, Nat.cast_one]
    rw [DirectSum.component.lof_self, h1, one_smul, finsum_unique]
    exact congrArg _ (funext isEmptyElim)
  rw [TrivDatum.vector, finsum_eq_sum_of_fintype, map_sum]
  refine (Finset.sum_congr rfl fun c _ => h c).trans ?_
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul k, Finset.card_univ, ← Nat.card_eq_fintype_card]
  refine congrArg (fun n : ℕ => (n : k) • _) (Nat.card_congr ?_)
  exact (Equiv.subtypeUnivEquiv fun _ _ => rfl).trans (Equiv.funUnique Unit Γ)

end GradedLines

end GradedTuraevViro
