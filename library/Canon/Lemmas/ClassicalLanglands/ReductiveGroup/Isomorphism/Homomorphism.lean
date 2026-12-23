/-
Homomorphisms of reductive groups from maps of the character lattices.
-/
import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Isomorphism.Frame
import Canon.Lemmas.Comodule.ExternalTensor

/-!
# The homomorphism theorem over triangular frames

Let two connected reductive groups have triangular frames with the same simple roots, and let a map
of the character lattices match the simple roots and coroots. Then one and only one homomorphism of
the groups induces it and takes one frame to the other: an irreducible representation of the target
has a partner for the source, so each function on the target has the same derivatives along words in
the frames as one on the source. The graph of the homomorphism is the subgroup of the product that
the pairs of matching vectors generate.

## Main results

* `HopfAlgebra.exists_bialgHom_of_forall_exists`: homomorphisms from functions of words.
* `RootPairing.Base.WeightRep.mapWeight`: representations with weights in another lattice.
* `HopfAlgebra.TriangularFrame.existsUnique_bialgHom`: the homomorphism theorem.
-/

noncomputable section

open Coalgebra Set TensorProduct

universe u v v' w w'

namespace HopfAlgebra

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type v} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {H' : Type v'}
  [CommRing H'] [HopfAlgebra k H'] {S : Type*}

/-- **Homomorphisms from functions of words.** If each function of words from the second group is
one from the first, there is a homomorphism of the groups that respects them. -/
theorem exists_bialgHom_of_forall_exists (v : S → PointDerivation k H)
    (v' : S → PointDerivation k H')
    (hv : LieSubalgebra.lieSpan k (PointDerivation k H) (range v) = ⊤)
    (h : ∀ f' : H', ∃ f : H, ∀ a,
      (wordDistribution v a).ofConv f = (wordDistribution v' a).ofConv f') :
    ∃ φ : H' →ₐc[k] H, ∀ a f',
      (wordDistribution v a).ofConv (φ f') = (wordDistribution v' a).ofConv f' := by
  let i := FDComod.includeLeftBialgHom k H H'
  let i' := FDComod.includeRightBialgHom k H H'
  let p : H ⊗[k] H' →ₐc[k] H := (Bialgebra.TensorProduct.rid k k H : H ⊗[k] k →ₐc[k] H).comp
    (Bialgebra.TensorProduct.map (BialgHom.id k H) (Bialgebra.counitBialgHom k H'))
  let p' : H ⊗[k] H' →ₐc[k] H' := (Bialgebra.TensorProduct.lid k H' : k ⊗[k] H' →ₐc[k] H').comp
    (Bialgebra.TensorProduct.map (Bialgebra.counitBialgHom k H) (BialgHom.id k H'))
  let w (s : S) : PointDerivation k (H ⊗[k] H') :=
    PointDerivation.map p (v s) + PointDerivation.map p' (v' s)
  let I := generatedIdeal (LieSubalgebra.lieSpan k (PointDerivation k (H ⊗[k] H'))
    (range w)).toSubmodule
  have hI : I.IsHopfIdeal k := isHopfIdeal_generatedIdeal _
  have hi (a f) : (wordDistribution w a).ofConv (i f) = (wordDistribution v a).ofConv f :=
    wordDistribution_map w v i (fun s f ↦ by
      have h1 : p (i f) = f :=
        (congrArg (· • f) (Bialgebra.counit_one (R := k))).trans (one_smul k f)
      have h2 : p' (i f) = counit (R := k) f • 1 := rfl
      simp [w, h1, h2, PointDerivation.toForm_one]) a f
  have hi' (a f) : (wordDistribution w a).ofConv (i' f) = (wordDistribution v' a).ofConv f :=
    wordDistribution_map w v' i' (fun s f ↦ by
      have h1 : p (i' f) = counit (R := k) f • 1 := rfl
      have h2 : p' (i' f) = f :=
        (congrArg (· • f) (Bialgebra.counit_one (R := k))).trans (one_smul k f)
      simp [w, h1, h2, PointDerivation.toForm_one]) a f
  let q := Bialgebra.Quotient.mkBialgHom (R := k) I
  have hq {f f'} : q (i f) = q (i' f') ↔ ∀ a,
      (wordDistribution v a).ofConv f = (wordDistribution v' a).ofConv f' := by
    refine Ideal.Quotient.eq.trans ((mem_generatedIdeal_lieSpan_range w).trans ?_)
    simp only [map_sub, hi, hi', sub_eq_zero]
  have hqi : Function.Bijective (q.comp i) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun f hf ↦ ?_, fun z ↦ ?_⟩
    · refine eq_zero_of_forall_wordDistribution v hv fun a ↦ ?_
      rw [hq.1 (hf.trans (by simp) : q (i f) = q (i' 0)), map_zero]
    · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | tmul x y =>
        obtain ⟨f, hf⟩ := h y
        have h1 : x ⊗ₜ[k] y = i x * i' y := by
          change x ⊗ₜ[k] y = x ⊗ₜ 1 * 1 ⊗ₜ y
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        refine ⟨x * f, (map_mul (q.comp i) x f).trans ?_⟩
        rw [h1]
        exact (congrArg (q (i x) * ·) (hq.2 hf)).trans (map_mul q _ _).symm
      | add x y hx hy =>
        obtain ⟨a, ha⟩ := hx
        obtain ⟨b, hb⟩ := hy
        exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
  let e := BialgEquiv.ofBijective (q.comp i) hqi
  refine ⟨(e.symm : _ →ₐc[k] H).comp (q.comp i'), fun a f' ↦ hq.1 ?_ a⟩
  exact e.apply_symm_apply (q (i' f'))

end HopfAlgebra

namespace RootPairing.Base.WeightRep

variable {ι X Y ι' X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] {P : RootDatum ι X Y} {P' : RootDatum ι' X' Y'} {k : Type*} [Field k]
  {b : P.Base} {b' : P'.Base} {V : Type*} [AddCommGroup V] [Module k V]
  (f : X' →+ X) (σ : b'.support ≃ b.support)
  (hroot : ∀ i : b'.support, f (P'.root i) = P.root (σ i))
  (hcoroot : ∀ (i : b'.support) x, P.coroot' (σ i) (f x) = P'.coroot' i x)

/-- A weighted representation with weights in another lattice. -/
def mapWeight (ρ : WeightRep k b' V) : WeightRep k b V where
  wt μ := ⨆ ν : f ⁻¹' {μ}, ρ.wt ν
  e i := ρ.e (σ.symm i)
  f i := ρ.f (σ.symm i)
  iSupIndep_wt μ := (ρ.iSupIndep_wt.disjoint_biSup_biSup
    (disjoint_compl_right (a := f ⁻¹' {μ}))).mono (iSup_le fun ν ↦ le_iSup₂_of_le ν.1 ν.2 le_rfl)
      (iSup₂_le fun _ h ↦ iSup_le fun ν ↦
        le_iSup₂_of_le ν.1 (fun h' ↦ h (ν.2.symm.trans h')) le_rfl)
  iSup_wt := top_unique (ρ.iSup_wt.ge.trans (iSup_le fun ν ↦
    le_iSup_of_le (f ν) (le_iSup_of_le ⟨ν, rfl⟩ le_rfl)))
  e_mem i μ x hx := by
    have h : ⨆ ν : f ⁻¹' {μ}, ρ.wt ν ≤
        (⨆ ν : f ⁻¹' {μ + P.root i}, ρ.wt ν).comap (ρ.e (σ.symm i)) := iSup_le fun ν y hy ↦
      le_iSup (fun ν : f ⁻¹' {μ + P.root i} ↦ ρ.wt ν) ⟨ν + P'.root (σ.symm i), by
        rw [mem_preimage, map_add, hroot, σ.apply_symm_apply, ν.2]
        rfl⟩ (ρ.e_mem _ ν y hy)
    exact h hx
  f_mem i μ x hx := by
    have h : ⨆ ν : f ⁻¹' {μ}, ρ.wt ν ≤
        (⨆ ν : f ⁻¹' {μ - P.root i}, ρ.wt ν).comap (ρ.f (σ.symm i)) := iSup_le fun ν y hy ↦
      le_iSup (fun ν : f ⁻¹' {μ - P.root i} ↦ ρ.wt ν) ⟨ν - P'.root (σ.symm i), by
        rw [mem_preimage, map_sub, hroot, σ.apply_symm_apply, ν.2]
        rfl⟩ (ρ.f_mem _ ν y hy)
    exact h hx
  comm i j μ x hx := by
    classical
    have h : ⨆ ν : f ⁻¹' {μ}, ρ.wt ν ≤ LinearMap.eqLocus
        (ρ.e (σ.symm i) ∘ₗ ρ.f (σ.symm j) - ρ.f (σ.symm j) ∘ₗ ρ.e (σ.symm i))
        (if i = j then ((P.coroot' i μ : ℤ) : k) • LinearMap.id else 0) := iSup_le fun ν y hy ↦ by
      refine (ρ.comm _ _ ν y hy).trans ?_
      rw [← hcoroot, σ.apply_symm_apply, show f ν = μ from ν.2]
      by_cases hij : i = j <;> simp [hij]
    refine (h hx).trans ?_
    split_ifs <;> rfl

variable (ρ : WeightRep k b' V)

/-- The raising operators. -/
theorem mapWeight_e (i : b'.support) : (ρ.mapWeight f σ hroot hcoroot).e (σ i) = ρ.e i :=
  congrArg ρ.e (σ.symm_apply_apply i)

/-- The lowering operators. -/
theorem mapWeight_f (i : b'.support) : (ρ.mapWeight f σ hroot hcoroot).f (σ i) = ρ.f i :=
  congrArg ρ.f (σ.symm_apply_apply i)

/-- A vector of weight `ν` gets the weight `f ν`. -/
theorem wt_le_mapWeight (ν : X') : ρ.wt ν ≤ (ρ.mapWeight f σ hroot hcoroot).wt (f ν) :=
  le_iSup (fun ν' : f ⁻¹' {f ν} ↦ ρ.wt ν') ⟨ν, rfl⟩

variable {ρ}

/-- Singular vectors stay singular. -/
theorem IsSingular.mapWeight {μ : X'} {x : V} (hx : ρ.IsSingular μ x) :
    (ρ.mapWeight f σ hroot hcoroot).IsSingular (f μ) x :=
  ⟨ρ.wt_le_mapWeight f σ hroot hcoroot μ hx.mem, fun i ↦ hx.e_eq_zero (σ.symm i)⟩

/-- Irreducibility is kept. -/
theorem IsSimple.mapWeight [CharZero k] [FiniteDimensional k V] [Fintype ι] [Fintype ι']
    [P.IsReduced] [P'.IsReduced] (hρ : ρ.IsSimple) :
    (ρ.mapWeight f σ hroot hcoroot).IsSimple := by
  refine ⟨hρ.nontrivial, fun S hS ↦ or_iff_not_imp_left.2 fun hS0 ↦ ?_⟩
  obtain ⟨μ, x, hx, hxS, hx0⟩ := WeightRep.exists_singular hS hS0
  obtain ⟨l, v, hv, hv0⟩ := hρ.exists_singular
  obtain ⟨g, hg, hgv⟩ := hρ.exists_equiv_highest hv hv0
  have h1 := b'.eq_smul_of_singular k l (x := g x) fun i ↦ by
    have h := hg.map_e i x
    rw [← ρ.mapWeight_e f σ hroot hcoroot, hx.e_eq_zero, map_zero] at h
    exact (congrArg Subtype.val h).symm
  have h2 : x = (g x : List b'.support →₀ k) [] • v := by
    refine g.injective (Subtype.ext ?_)
    rw [map_smul, Submodule.coe_smul, hgv]
    exact h1
  have h3 : v ∈ S := by
    have h0 : (g x : List b'.support →₀ k) [] ≠ 0 := fun h ↦ hx0 (by rw [h2, h, zero_smul])
    rw [h2] at hxS
    exact (S.smul_mem_iff h0).1 hxS
  refine top_unique ((hρ.lowerSpan_eq_top hv hv0).ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨w, rfl⟩
  induction w with
  | nil => exact h3
  | cons i w ih =>
    have h := hS.f_mem (σ i) _ ih
    rw [mapWeight_f] at h
    exact h

end RootPairing.Base.WeightRep

namespace HopfAlgebra.TriangularFrame

open CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type v} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {H' : Type v'} [CommRing H']
  [HopfAlgebra k H'] [ConnectedSpace (PrimeSpectrum H')] {X : Type w} [AddCommGroup X]
  [Module.Free ℤ X] {X' : Type w'} [AddCommGroup X'] [Module.Free ℤ X']
  {ι Y ι' Y' : Type*} [AddCommGroup Y] [AddCommGroup Y'] [Fintype ι] [Fintype ι']
  {P : RootDatum ι X Y} {P' : RootDatum ι' X' Y'} [P.IsReduced] [P'.IsReduced]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {φ' : H' →ₐc[k] AddMonoidAlgebra k X'}
  {b : P.Base} {b' : P'.Base} (F : TriangularFrame φ b) (F' : TriangularFrame φ' b')
  (f : X' →+ X) (σ : b'.support ≃ b.support)
  (hroot : ∀ i : b'.support, f (P'.root i) = P.root (σ i))
  (hcoroot : ∀ (i : b'.support) x, P.coroot' (σ i) (f x) = P'.coroot' i x)

include hroot hcoroot in
/-- An irreducible representation of the second group has a partner for the first on which the
frames act alike. -/
theorem exists_pullback [Algebra.FiniteType k H] [Algebra.FiniteType k H'] (M : FDComod k H')
    (hM : Simple M) : ∃ (N : FDComod k H) (g : M ≃ₗ[k] N),
      (∀ l x, g (M.lieAction (torusLie φ' (l.comp f)) x) = N.lieAction (torusLie φ l) (g x)) ∧
        (∀ i x, g (M.lieAction (F'.e i) x) = N.lieAction (F.e (σ i)) (g x)) ∧
          ∀ i x, g (M.lieAction (F'.f i) x) = N.lieAction (F.f (σ i)) (g x) := by
  have hs := (simple_iff_isSimple (F := F')).1 hM
  obtain ⟨μ, v, hv, hv0⟩ := hs.exists_singular
  have hl : ∀ i ∈ b.support, 0 ≤ P.coroot' i (f μ) := fun i hi ↦ by
    have h := hcoroot (σ.symm ⟨i, hi⟩) μ
    rw [σ.apply_symm_apply] at h
    exact h ▸ hv.coroot'_nonneg hv0 (σ.symm ⟨i, hi⟩).2
  obtain ⟨N, hN, x, hx, hx0⟩ := exists_simple_of_dominant (F := F) hl
  obtain ⟨g, hg⟩ := (hs.mapWeight f σ hroot hcoroot).exists_equiv (simple_iff_isSimple.1 hN)
    (hv.mapWeight f σ hroot hcoroot) hv0 hx hx0
  refine ⟨N, g, fun l y ↦ ?_, fun i y ↦ ?_, fun i y ↦ ?_⟩
  · refine LinearMap.congr_fun ((F'.weightRep M).hom_ext
      (g := (g : M →ₗ[k] N) ∘ₗ M.lieAction (torusLie φ' (l.comp f)))
      (g' := N.lieAction (torusLie φ l) ∘ₗ (g : M →ₗ[k] N)) fun ν z hz ↦ ?_) y
    have hgz : g z ∈ FDComod.weightSpace φ N (f ν) :=
      hg.wt_mem (f ν) z ((F'.weightRep M).wt_le_mapWeight f σ hroot hcoroot ν hz)
    show g (M.lieAction _ z) = N.lieAction (torusLie φ l) (g z)
    rw [M.lieAction_torusLie_of_mem hz, map_smul, N.lieAction_torusLie_of_mem hgz,
      AddMonoidHom.comp_apply]
  · have h := hg.map_e (σ i) y
    rw [(F'.weightRep M).mapWeight_e] at h
    exact h
  · have h := hg.map_f (σ i) y
    rw [(F'.weightRep M).mapWeight_f] at h
    exact h

include hroot hcoroot in
/-- **The homomorphism theorem over triangular frames**: a map of the character lattices that
matches simple roots and coroots is induced by one homomorphism of the groups. -/
theorem existsUnique_bialgHom (hH : IsReductive k H) (hH' : IsReductive k H') :
    ∃! Φ : H' →ₐc[k] H,
      (∀ l a, PointDerivation.toForm k H (torusLie φ l) (Φ a) =
          PointDerivation.toForm k H' (torusLie φ' (l.comp f)) a) ∧
        (∀ i a, PointDerivation.toForm k H (F.e (σ i)) (Φ a) =
          PointDerivation.toForm k H' (F'.e i) a) ∧
          ∀ i a, PointDerivation.toForm k H (F.f (σ i)) (Φ a) =
            PointDerivation.toForm k H' (F'.f i) a := by
  have : Algebra.Smooth k H := hH.1
  have : Algebra.Smooth k H' := hH'.1
  let v := Sum.elim (torusLie φ) (Sum.elim F.e F.f)
  let v' := Sum.elim (fun l : X →+ k ↦ torusLie φ' (l.comp f))
    (Sum.elim (F'.e ∘ σ.symm) (F'.f ∘ σ.symm))
  have key (Φ : H' →ₐc[k] H) :
      (∀ s a, PointDerivation.toForm k H (v s) (Φ a) = PointDerivation.toForm k H' (v' s) a) ↔
      (∀ l a, PointDerivation.toForm k H (torusLie φ l) (Φ a) =
          PointDerivation.toForm k H' (torusLie φ' (l.comp f)) a) ∧
        (∀ i a, PointDerivation.toForm k H (F.e (σ i)) (Φ a) =
          PointDerivation.toForm k H' (F'.e i) a) ∧
          ∀ i a, PointDerivation.toForm k H (F.f (σ i)) (Φ a) =
            PointDerivation.toForm k H' (F'.f i) a := by
    simp only [Sum.forall, v, v', Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    refine and_congr Iff.rfl (and_congr ?_ ?_) <;>
      exact (σ.forall_congr_left.trans (by simp)).symm
  obtain ⟨Φ, hΦ⟩ := exists_bialgHom_of_forall_exists v v' F.lieSpan_generators fun a ↦
    (hH'.forall_exists_wordDistribution_eq v' v (fun M hM ↦ by
      obtain ⟨N, g, ht, he, hf⟩ := F.exists_pullback F' f σ hroot hcoroot M hM
      refine ⟨N, g, ?_⟩
      rintro (l | i | i) x
      · exact ht l x
      · simpa [v, v'] using he (σ.symm i) x
      · simpa [v, v'] using hf (σ.symm i) x) a).imp fun _ h c ↦ (h c).symm
  have hΦ' (s a) : PointDerivation.toForm k H (v s) (Φ a) =
      PointDerivation.toForm k H' (v' s) a := by
    simpa using hΦ (FreeAlgebra.ι k s) a
  exact ⟨Φ, (key Φ).1 hΦ', fun Ψ hΨ ↦
    eq_of_forall_toForm_eq v v' F.lieSpan_generators ((key Ψ).2 hΨ) hΦ'⟩

end HopfAlgebra.TriangularFrame
