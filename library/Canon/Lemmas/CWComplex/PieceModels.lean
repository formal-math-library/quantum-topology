/-
Based models of pieces: transport, uniqueness of the torsion, iterated gluing.
-/
import Canon.Lemmas.CWComplex.PieceGluing
import Canon.Lemmas.GroupRing.TrivialUnits
import Canon.Lemmas.Torsion.BasedHomotopyInvariance

/-!
# Models of pieces

A based model of a piece is a based free complex over the group ring with a map to the equivariant
singular chains bijective on homology.  Models go along equivariant homeomorphisms, two models of
one space have torsions differing by the image of a unit, and gluing disjoint pieces one at a
time to a space gives a model of the whole.

## Main results

* `Topology.RelCWComplex.exists_model_of_homeomorph`.
* `Topology.RelCWComplex.exists_unit_acyclicTorsion_eq_of_models`.
* `IsQuotientCoveringMap.exists_model_of_finset_union`.
-/

open CategoryTheory Set ChainComplex AlgebraicTopology

universe u

namespace ChainComplex

variable {R : Type u} [Ring R] {P S : ChainComplex (ModuleCat.{u} R) ℕ} {g : P ⟶ S}

/-- A map bijective in every degree is injective on homology. -/
theorem injectiveOnHomology_of_bijective (hg : ∀ n, Function.Bijective (g.f n).hom) :
    InjectiveOnHomology g := fun n c _ ⟨w, hw⟩ => by
  obtain ⟨v, rfl⟩ := (hg (n + 1)).2 w
  exact ⟨v, (hg n).1 (hw.trans (map_d_apply g n v).symm)⟩

/-- A map bijective in every degree is surjective on homology. -/
theorem surjectiveOnHomology_of_bijective (hg : ∀ n, Function.Bijective (g.f n).hom) :
    SurjectiveOnHomology g := fun n r hr => by
  obtain ⟨c, rfl⟩ := (hg n).2 r
  refine ⟨c, 0, ?_, by rw [map_zero, add_zero]⟩
  cases n with
  | zero => trivial
  | succ n =>
    exact (hg n).1 ((map_d_apply g n c).trans (hr.trans (map_zero _).symm))

end ChainComplex

namespace Topology.RelCWComplex

variable {E A G : Type u} [TopologicalSpace E] [TopologicalSpace A] [CommGroup G] [MulAction G E]
  [MulAction G A] [ContinuousConstSMul G E] [ContinuousConstSMul G A]

/-- An equivariant homeomorphism is bijective on the equivariant chains. -/
theorem bijective_equivariantChainMap (e : A ≃ₜ E) (he : ∀ (g : G) (x : A), e (g • x) = g • e x)
    (n : ℕ) : Function.Bijective ((equivariantChainMap ℤ (e : C(A, E)) he).f n).hom := by
  refine ⟨injective_equivariantChainMap ℤ e.injective he n, fun y => ?_⟩
  refine ⟨(singularRepresentation ℤ A G n).asModuleEquiv.symm
    (((singularChainMap ℤ (e.symm : C(E, A))).f n).hom (singularChainOf y)),
    (singularRepresentation ℤ E G n).asModuleEquiv.injective ?_⟩
  refine (singularChainOf_equivariantChainMap ℤ (e : C(A, E)) he n _).trans ?_
  refine (congrArg ((singularChainMap ℤ (e : C(A, E))).f n).hom
    (LinearEquiv.apply_symm_apply _ _)).trans ?_
  have h : singularChainMap ℤ (e.symm : C(E, A)) ≫ singularChainMap ℤ (e : C(A, E)) = 𝟙 _ := by
    rw [← singularChainMap_comp]
    simp [singularChainMap_id]
  exact congrArg (fun φ => (φ.f n).hom (singularChainOf y)) h

/-- An equivariant homeomorphism carries models to models. -/
theorem exists_model_of_homeomorph (e : A ≃ₜ E) (he : ∀ (g : G) (x : A), e (g • x) = g • e x)
    {P : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ}
    {g : P ⟶ equivariantSingularComplex ℤ A G} (hi : InjectiveOnHomology g)
    (hs : SurjectiveOnHomology g) :
    ∃ g' : P ⟶ equivariantSingularComplex ℤ E G,
      InjectiveOnHomology g' ∧ SurjectiveOnHomology g' := by
  have hb := bijective_equivariantChainMap e he
  refine ⟨g ≫ equivariantChainMap ℤ (e : C(A, E)) he, hi.comp ?_, hs.comp ?_⟩
  · exact injectiveOnHomology_of_bijective hb
  · exact surjectiveOnHomology_of_bijective hb

/-- **Uniqueness**: two based models of one space have, through a ring `Λ`, torsions which differ
by the image of a unit of `Λ`. -/
theorem exists_unit_acyclicTorsion_eq_of_models
    {P Q : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ}
    {g : P ⟶ equivariantSingularComplex ℤ A G} (hi : InjectiveOnHomology g)
    (hs : SurjectiveOnHomology g) {g' : Q ⟶ equivariantSingularComplex ℤ A G}
    (hi' : InjectiveOnHomology g') (hs' : SurjectiveOnHomology g') {N N' : ℕ → ℕ}
    (b : ∀ n, Module.Basis (Fin (N n)) (MonoidAlgebra ℤ G) (P.X n))
    (b' : ∀ n, Module.Basis (Fin (N' n)) (MonoidAlgebra ℤ G) (Q.X n)) (m : ℕ)
    (hm : ∀ i, m < i → N i = 0) (hm' : ∀ i, m < i → N' i = 0) {Λ : Type u} [CommRing Λ]
    (ψ : MonoidAlgebra ℤ G →+* Λ) {K : Type u} [Field K] (ι : Λ →+* K) :
    ∃ v : Λˣ,
      Torsion.acyclicTorsion (ExtendScalars.complex (ι.comp ψ) P)
          (fun n => ExtendScalars.basis (ι.comp ψ) (b n)) =
        ι v * Torsion.acyclicTorsion (ExtendScalars.complex (ι.comp ψ) Q)
          (fun n => ExtendScalars.basis (ι.comp ψ) (b' n)) := by
  obtain ⟨h, h', t, t', ht₀, ht, ht₀', ht'⟩ :=
    ChainComplex.exists_homotopy_inverse b b' hi' hs' hi hs
  exact Torsion.exists_unit_acyclicTorsion_extendScalars_eq_of_homotopy ψ ι b b' h h' t t' ht₀ ht
    ht₀' ht' m hm hm'

end Topology.RelCWComplex

namespace IsQuotientCoveringMap

open Topology.RelCWComplex

variable {F X G : Type u} [TopologicalSpace F] [TopologicalSpace X] [CommGroup G] [MulAction G F]
  [ContinuousConstSMul G F] {q : F → X}

/-- **Iterated gluing.**  Disjoint parts `B i` whose interiors with that of `S` cover the base are
glued to `S` one at a time: from based models over `S`, the `B i` and the `S ∩ B i` a based model
of `F`, whose torsion, where those of the intersections are not zero, is up to sign that over `S`
times the quotients of those over the `B i` and the intersections. -/
theorem exists_model_of_finset_union (hq : IsQuotientCoveringMap q G) {ι : Type*} [Fintype ι]
    (S : Set X) (B : ι → Set X) (hdis : Pairwise (Function.onFun Disjoint B))
    (hcov : ∀ x, x ∈ interior S ∨ ∃ i, x ∈ interior (B i)) :
    letI := hq.mulActionPreimage S
    letI := fun i => hq.mulActionPreimage (B i)
    letI := fun i => hq.mulActionPreimage (S ∩ B i)
    haveI := hq.continuousConstSMul_preimage S
    haveI := fun i => hq.continuousConstSMul_preimage (B i)
    haveI := fun i => hq.continuousConstSMul_preimage (S ∩ B i)
    ∀ {Q : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ}
      {g₁ : Q ⟶ equivariantSingularComplex ℤ ↥(q ⁻¹' S) G}
      (_ : InjectiveOnHomology g₁) (_ : SurjectiveOnHomology g₁)
      {R P : ι → ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ}
      {g₂ : ∀ i, R i ⟶ equivariantSingularComplex ℤ ↥(q ⁻¹' B i) G}
      (_ : ∀ i, InjectiveOnHomology (g₂ i)) (_ : ∀ i, SurjectiveOnHomology (g₂ i))
      {g₀ : ∀ i, P i ⟶ equivariantSingularComplex ℤ ↥(q ⁻¹' (S ∩ B i)) G}
      (_ : ∀ i, InjectiveOnHomology (g₀ i)) (_ : ∀ i, SurjectiveOnHomology (g₀ i))
      {N₁ : ℕ → ℕ} {N₂ N₀ : ι → ℕ → ℕ}
      (b : ∀ n, Module.Basis (Fin (N₁ n)) (MonoidAlgebra ℤ G) (Q.X n))
      (b' : ∀ i n, Module.Basis (Fin (N₂ i n)) (MonoidAlgebra ℤ G) ((R i).X n))
      (c : ∀ i n, Module.Basis (Fin (N₀ i n)) (MonoidAlgebra ℤ G) ((P i).X n))
      (m : ℕ) (_ : ∀ j, m < j → N₁ j = 0) (_ : ∀ i j, m < j → N₂ i j = 0)
      (_ : ∀ i j, m < j → N₀ i j = 0),
    ∃ (N : ℕ → ℕ) (M : ℕ) (U : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ)
      (d : ∀ n, Module.Basis (Fin (N n)) (MonoidAlgebra ℤ G) (U.X n))
      (g : U ⟶ equivariantSingularComplex ℤ F G),
      InjectiveOnHomology g ∧ SurjectiveOnHomology g ∧ (∀ j, M < j → N j = 0) ∧
      ∀ {K : Type u} [Field K] (φ : MonoidAlgebra ℤ G →+* K),
        (∀ i, Torsion.acyclicTorsion (ExtendScalars.complex φ (P i))
            (fun n => ExtendScalars.basis φ (c i n)) ≠ 0) →
        ∃ ε : ℤˣ, Torsion.acyclicTorsion (ExtendScalars.complex φ U)
            (fun n => ExtendScalars.basis φ (d n)) = ((ε : ℤ) : K) *
          (Torsion.acyclicTorsion (ExtendScalars.complex φ Q)
              (fun n => ExtendScalars.basis φ (b n)) *
            ∏ i, (Torsion.acyclicTorsion (ExtendScalars.complex φ (R i))
                (fun n => ExtendScalars.basis φ (b' i n)) *
              (Torsion.acyclicTorsion (ExtendScalars.complex φ (P i))
                (fun n => ExtendScalars.basis φ (c i n)))⁻¹)) := by
  classical
  let _ := hq.mulActionPreimage S
  let _ := fun i => hq.mulActionPreimage (B i)
  let _ := fun i => hq.mulActionPreimage (S ∩ B i)
  have := hq.continuousConstSMul_preimage S
  have := fun i => hq.continuousConstSMul_preimage (B i)
  have := fun i => hq.continuousConstSMul_preimage (S ∩ B i)
  intro Q g₁ hi₁ hs₁ R P g₂ hi₂ hs₂ g₀ hi₀ hs₀ N₁ N₂ N₀ b b' c m hm₁ hm₂ hm₀
  let Y : Finset ι → Set X := fun s => S ∪ ⋃ i ∈ s, B i
  suffices key : ∀ s : Finset ι,
      letI := hq.mulActionPreimage (Y s)
      haveI := hq.continuousConstSMul_preimage (Y s)
      ∃ (N : ℕ → ℕ) (M : ℕ) (U : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ)
        (d : ∀ n, Module.Basis (Fin (N n)) (MonoidAlgebra ℤ G) (U.X n))
        (g : U ⟶ equivariantSingularComplex ℤ ↥(q ⁻¹' Y s) G),
        InjectiveOnHomology g ∧ SurjectiveOnHomology g ∧ (∀ j, M < j → N j = 0) ∧
        ∀ {K : Type u} [Field K] (φ : MonoidAlgebra ℤ G →+* K),
          (∀ i, Torsion.acyclicTorsion (ExtendScalars.complex φ (P i))
              (fun n => ExtendScalars.basis φ (c i n)) ≠ 0) →
          ∃ ε : ℤˣ, Torsion.acyclicTorsion (ExtendScalars.complex φ U)
              (fun n => ExtendScalars.basis φ (d n)) = ((ε : ℤ) : K) *
            (Torsion.acyclicTorsion (ExtendScalars.complex φ Q)
                (fun n => ExtendScalars.basis φ (b n)) *
              ∏ i ∈ s, (Torsion.acyclicTorsion (ExtendScalars.complex φ (R i))
                  (fun n => ExtendScalars.basis φ (b' i n)) *
                (Torsion.acyclicTorsion (ExtendScalars.complex φ (P i))
                  (fun n => ExtendScalars.basis φ (c i n)))⁻¹)) by
    obtain ⟨N, M, U, d, g, hi, hs, hM, hτ⟩ := key Finset.univ
    have huniv : q ⁻¹' Y Finset.univ = univ := preimage_eq_univ_iff.2 fun x _ => by
      rcases hcov x with h | ⟨i, h⟩
      · exact Or.inl (interior_subset h)
      · exact Or.inr (mem_biUnion (Finset.mem_univ i) (interior_subset h))
    let _ := hq.mulActionPreimage (Y Finset.univ)
    have := hq.continuousConstSMul_preimage (Y Finset.univ)
    obtain ⟨g', hi', hs'⟩ := exists_model_of_homeomorph
      ((Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ F)) (fun _ _ => rfl) hi hs
    exact ⟨N, M, U, d, g', hi', hs', hM, hτ⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    let _ := hq.mulActionPreimage (Y ∅)
    have := hq.continuousConstSMul_preimage (Y ∅)
    have hY : S = Y ∅ := by simp [Y]
    obtain ⟨g', hi', hs'⟩ := exists_model_of_homeomorph (G := G)
      (Homeomorph.setCongr (congrArg (q ⁻¹' ·) hY)) (fun _ _ => rfl) hi₁ hs₁
    exact ⟨N₁, m, Q, b, g', hi', hs', hm₁, fun {K} _ φ _ => ⟨1, by simp⟩⟩
  | insert i s his ih =>
    let _ := hq.mulActionPreimage (Y s)
    let _ := hq.mulActionPreimage (Y (insert i s))
    have := hq.continuousConstSMul_preimage (Y s)
    have := hq.continuousConstSMul_preimage (Y (insert i s))
    obtain ⟨N, M, U, d, g, hi, hs, hM, hτ⟩ := ih
    have hY : Y (insert i s) = Y s ∪ B i := by
      simp only [Y, Finset.set_biUnion_insert]
      rw [union_comm (B i), ← union_assoc]
    have hsub : Y s ⊆ Y (insert i s) := hY ▸ subset_union_left
    have hsubB : B i ⊆ Y (insert i s) := hY ▸ subset_union_right
    have hmeet : Y s ∩ B i ⊆ S := by
      rintro x ⟨hx | hx, hxi⟩
      · exact hx
      · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
        exact absurd hxi (Set.disjoint_left.1 (hdis (ne_of_mem_of_not_mem hj his)) hxj)
    let jA : C(↥(q ⁻¹' Y s), ↥(q ⁻¹' Y (insert i s))) :=
      ⟨fun x => ⟨x, hsub x.2⟩, continuous_subtype_val.subtype_mk _⟩
    let jB : C(↥(q ⁻¹' B i), ↥(q ⁻¹' Y (insert i s))) :=
      ⟨fun x => ⟨x, hsubB x.2⟩, continuous_subtype_val.subtype_mk _⟩
    let iA : C(↥(q ⁻¹' (S ∩ B i)), ↥(q ⁻¹' Y s)) :=
      ⟨fun x => ⟨x, Or.inl x.2.1⟩, continuous_subtype_val.subtype_mk _⟩
    let iB : C(↥(q ⁻¹' (S ∩ B i)), ↥(q ⁻¹' B i)) :=
      ⟨fun x => ⟨x, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩
    have hrA : range jA = Subtype.val ⁻¹' (q ⁻¹' Y s) :=
      ext fun x => ⟨by rintro ⟨y, rfl⟩; exact y.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩
    have hrB : range jB = Subtype.val ⁻¹' (q ⁻¹' B i) :=
      ext fun x => ⟨by rintro ⟨y, rfl⟩; exact y.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩
    have hint : ∀ {Z : Set X} {x : ↥(q ⁻¹' Y (insert i s))}, q x ∈ interior Z →
        x ∈ interior (Subtype.val ⁻¹' (q ⁻¹' Z)) := fun {Z x} hx => interior_maximal
      (preimage_mono (preimage_mono interior_subset))
      ((isOpen_interior.preimage hq.isCoveringMap.continuous).preimage continuous_subtype_val) hx
    have hcovE : interior (range jA) ∪ interior (range jB) = univ := by
      rw [hrA, hrB]
      refine eq_univ_of_forall fun x => ?_
      rcases hcov (q x) with hx | ⟨j, hx⟩
      · exact Or.inl (interior_mono (preimage_mono (preimage_mono subset_union_left)) (hint hx))
      rcases eq_or_ne j i with rfl | hji
      · exact Or.inr (hint hx)
      refine Or.inl (interior_maximal (fun y hy => ?_)
        ((isOpen_interior.preimage hq.isCoveringMap.continuous).preimage continuous_subtype_val) hx)
      have hyY : q y ∈ Y s ∪ B i := hY ▸ y.2
      exact hyY.resolve_right (Set.disjoint_left.1 (hdis hji) (interior_subset hy))
    obtain ⟨N', U', d', g', hgi, hgs, hm', hτ'⟩ := Topology.RelCWComplex.exists_model_of_union
      (jA := jA) (jB := jB) (iA := iA) (iB := iB)
      (Topology.IsEmbedding.inclusion (preimage_mono hsub))
      (Topology.IsEmbedding.inclusion (preimage_mono hsubB))
      (Topology.IsEmbedding.inclusion (preimage_mono
        (inter_subset_right.trans hsubB : S ∩ B i ⊆ Y (insert i s))))
      rfl (by
        rw [hrA, hrB]
        exact fun x hx => ⟨⟨x, hmeet ⟨hx.1, hx.2⟩, hx.2⟩, rfl⟩)
      hcovE (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (hi₀ i) (hs₀ i) hi hs (hi₂ i) (hs₂ i) (c i) d (b' i) (max m M)
      (fun j hj => hm₀ i j ((le_max_left m M).trans_lt hj))
      (fun j hj => hM j ((le_max_right m M).trans_lt hj))
      (fun j hj => hm₂ i j ((le_max_left m M).trans_lt hj))
    refine ⟨N', max m M + 1, U', d', g', hgi, hgs, hm', fun {K} _ φ hP => ?_⟩
    obtain ⟨ε, hε⟩ := hτ φ hP
    obtain ⟨δ, hδ⟩ := hτ' φ (hP i)
    refine ⟨δ * ε, hδ.trans ?_⟩
    rw [hε, Finset.prod_insert his]
    push_cast
    ring

end IsQuotientCoveringMap
