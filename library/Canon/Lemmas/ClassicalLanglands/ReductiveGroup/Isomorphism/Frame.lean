/-
The isomorphism theorem for groups with triangular frames.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Isomorphism.Coefficient
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.DominantWeight

/-!
# The isomorphism theorem over triangular frames

Two connected reductive groups with triangular frames, and a bijection of the character lattices
with a bijection of the simple roots that match simple roots and coroots, have one and only one
isomorphism of the groups inducing these on the frames: irreducible representations correspond
by highest weights, so the functions have the same derivatives along words in the frames.

## Main results

* `RootPairing.Base.WeightRep.reindex`: change of the based root datum.
* `HopfAlgebra.TriangularFrame.existsUnique_bialgEquiv`: the isomorphism theorem.
-/

noncomputable section

open Set

universe u v v' w w'

namespace RootPairing.Base.WeightRep

variable {ι X Y ι' X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] {P : RootDatum ι X Y} {P' : RootDatum ι' X' Y'} {k : Type*} [Field k]
  {b : P.Base} {b' : P'.Base} {V : Type*} [AddCommGroup V] [Module k V]
  (f : X' ≃+ X) (σ : b'.support ≃ b.support)
  (hroot : ∀ i : b'.support, f (P'.root i) = P.root (σ i))
  (hcoroot : ∀ (i : b'.support) x, P.coroot' (σ i) (f x) = P'.coroot' i x)

/-- A weighted representation along matching simple roots and coroots. -/
def reindex (ρ : WeightRep k b V) : WeightRep k b' V where
  wt μ := ρ.wt (f μ)
  e i := ρ.e (σ i)
  f i := ρ.f (σ i)
  iSupIndep_wt := ρ.iSupIndep_wt.comp f.injective
  iSup_wt := (f.toEquiv.iSup_comp (g := ρ.wt)).trans ρ.iSup_wt
  e_mem i μ x hx := by
    rw [map_add, hroot]
    exact ρ.e_mem _ _ x hx
  f_mem i μ x hx := by
    rw [map_sub, hroot]
    exact ρ.f_mem _ _ x hx
  comm i j μ x hx := by
    rw [ρ.comm _ _ _ x hx]
    by_cases h : i = j
    · rw [if_pos h, if_pos (congrArg σ h), hcoroot]
    · rw [if_neg h, if_neg (σ.injective.ne h)]

variable {ρ : WeightRep k b V}

/-- Singular vectors stay singular. -/
theorem IsSingular.reindex {μ : X'} {x : V} (hx : ρ.IsSingular (f μ) x) :
    (ρ.reindex f σ hroot hcoroot).IsSingular μ x :=
  ⟨hx.mem, fun i ↦ hx.e_eq_zero (σ i)⟩

/-- Irreducibility is kept. -/
theorem IsSimple.reindex (hρ : ρ.IsSimple) : (ρ.reindex f σ hroot hcoroot).IsSimple := by
  refine ⟨hρ.nontrivial, fun S hS ↦ hρ.eq_bot_or_eq_top S ⟨?_, fun i x hx ↦ ?_, fun i x hx ↦ ?_⟩⟩
  · exact hS.le_iSup.trans_eq (f.toEquiv.iSup_comp (g := fun μ ↦ S ⊓ ρ.wt μ))
  · rw [← σ.apply_symm_apply i]
    exact hS.e_mem (σ.symm i) x hx
  · rw [← σ.apply_symm_apply i]
    exact hS.f_mem (σ.symm i) x hx

end RootPairing.Base.WeightRep

namespace HopfAlgebra.TriangularFrame

open CategoryTheory RootPairing

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type v} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {H' : Type v'} [CommRing H']
  [HopfAlgebra k H'] [ConnectedSpace (PrimeSpectrum H')] {X : Type w} [AddCommGroup X]
  [Module.Free ℤ X] {X' : Type w'} [AddCommGroup X'] [Module.Free ℤ X']
  {ι Y ι' Y' : Type*} [AddCommGroup Y] [AddCommGroup Y'] [Fintype ι] [Fintype ι']
  {P : RootDatum ι X Y} {P' : RootDatum ι' X' Y'} [P.IsReduced] [P'.IsReduced]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {φ' : H' →ₐc[k] AddMonoidAlgebra k X'}
  {b : P.Base} {b' : P'.Base} (F : TriangularFrame φ b) (F' : TriangularFrame φ' b')
  (f : X' ≃+ X) (σ : b'.support ≃ b.support)
  (hroot : ∀ i : b'.support, f (P'.root i) = P.root (σ i))
  (hcoroot : ∀ (i : b'.support) x, P.coroot' (σ i) (f x) = P'.coroot' i x)

omit [CharZero k] [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] [Module.Free ℤ X]
  [Fintype ι] [P.IsReduced] in
/-- The torus and the root vectors of a frame as one family generating the Lie algebra. -/
theorem lieSpan_generators : LieSubalgebra.lieSpan k (PointDerivation k H)
    (range (Sum.elim (torusLie φ) (Sum.elim F.e F.f))) = ⊤ := by
  rw [Set.Sum.elim_range, Set.Sum.elim_range, ← union_assoc]
  exact F.lieSpan_eq_top

include hroot hcoroot in
/-- An irreducible representation of the first group has a partner for the second on which the
frames act alike. -/
theorem exists_partner [Algebra.FiniteType k H] [Algebra.FiniteType k H'] (M : FDComod k H)
    (hM : Simple M) : ∃ (M' : FDComod k H') (g : M ≃ₗ[k] M'),
      (∀ l x, g (M.lieAction (torusLie φ l) x) =
          M'.lieAction (torusLie φ' (l.comp f.toAddMonoidHom)) (g x)) ∧
        (∀ i x, g (M.lieAction (F.e (σ i)) x) = M'.lieAction (F'.e i) (g x)) ∧
          ∀ i x, g (M.lieAction (F.f (σ i)) x) = M'.lieAction (F'.f i) (g x) := by
  have hs := (simple_iff_isSimple (F := F)).1 hM
  obtain ⟨μ, v, hv, hv0⟩ := hs.exists_singular
  have hl : ∀ i ∈ b'.support, 0 ≤ P'.coroot' i (f.symm μ) := fun i hi ↦ by
    rw [← hcoroot ⟨i, hi⟩, f.apply_symm_apply]
    exact hv.coroot'_nonneg hv0 (σ ⟨i, hi⟩).2
  obtain ⟨N, hN, x, hx, hx0⟩ := exists_simple_of_dominant (F := F') hl
  obtain ⟨g, hg⟩ := (hs.reindex f σ hroot hcoroot).exists_equiv (simple_iff_isSimple.1 hN)
    (l := f.symm μ) (Base.WeightRep.IsSingular.reindex f σ hroot hcoroot
      (by rw [f.apply_symm_apply]; exact hv)) hv0 hx hx0
  refine ⟨N, g, fun l y ↦ ?_, hg.map_e, hg.map_f⟩
  refine LinearMap.congr_fun ((F.weightRep M).hom_ext
    (g := (g : M →ₗ[k] N) ∘ₗ M.lieAction (torusLie φ l))
    (g' := N.lieAction (torusLie φ' (l.comp f.toAddMonoidHom)) ∘ₗ (g : M →ₗ[k] N))
    fun ν z hz ↦ ?_) y
  have hgz : g z ∈ FDComod.weightSpace φ' N (f.symm ν) := hg.wt_mem (f.symm ν) z (by
    show z ∈ (F.weightRep M).wt (f (f.symm ν))
    rwa [f.apply_symm_apply])
  show g (M.lieAction (torusLie φ l) z) = N.lieAction _ (g z)
  rw [M.lieAction_torusLie_of_mem hz, map_smul, N.lieAction_torusLie_of_mem hgz,
    AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, f.apply_symm_apply]

include hroot hcoroot in
/-- **The isomorphism theorem over triangular frames.** -/
theorem existsUnique_bialgEquiv (hH : IsReductive k H) (hH' : IsReductive k H') :
    ∃! Φ : H' ≃ₐc[k] H,
      (∀ l a, PointDerivation.toForm k H (torusLie φ l) (Φ a) =
          PointDerivation.toForm k H' (torusLie φ' (l.comp f.toAddMonoidHom)) a) ∧
        (∀ i a, PointDerivation.toForm k H (F.e (σ i)) (Φ a) =
          PointDerivation.toForm k H' (F'.e i) a) ∧
          ∀ i a, PointDerivation.toForm k H (F.f (σ i)) (Φ a) =
            PointDerivation.toForm k H' (F'.f i) a := by
  have : Algebra.Smooth k H := hH.1
  have : Algebra.Smooth k H' := hH'.1
  let v := Sum.elim (torusLie φ) (Sum.elim F.e F.f)
  let v' := Sum.elim (fun l : X →+ k ↦ torusLie φ' (l.comp f.toAddMonoidHom))
    (Sum.elim (F'.e ∘ σ.symm) (F'.f ∘ σ.symm))
  have hsurj : Function.Surjective fun l : X →+ k ↦ l.comp f.toAddMonoidHom := fun l' ↦
    ⟨l'.comp f.symm.toAddMonoidHom, AddMonoidHom.ext fun x ↦ by simp⟩
  have hv' : LieSubalgebra.lieSpan k (PointDerivation k H') (range v') = ⊤ := by
    have h : range v' = range (Sum.elim (torusLie φ') (Sum.elim F'.e F'.f)) := by
      simp only [v', Set.Sum.elim_range, σ.symm.surjective.range_comp]
      congr 1
      exact hsurj.range_comp (torusLie φ')
    rw [h, lieSpan_generators]
  have key : ∀ Φ : H' ≃ₐc[k] H,
      (∀ s a, PointDerivation.toForm k H (v s) (Φ a) = PointDerivation.toForm k H' (v' s) a) ↔
      (∀ l a, PointDerivation.toForm k H (torusLie φ l) (Φ a) =
          PointDerivation.toForm k H' (torusLie φ' (l.comp f.toAddMonoidHom)) a) ∧
        (∀ i a, PointDerivation.toForm k H (F.e (σ i)) (Φ a) =
          PointDerivation.toForm k H' (F'.e i) a) ∧
          ∀ i a, PointDerivation.toForm k H (F.f (σ i)) (Φ a) =
            PointDerivation.toForm k H' (F'.f i) a := fun Φ ↦ by
    simp only [Sum.forall, v, v', Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    refine and_congr Iff.rfl (and_congr ?_ ?_) <;>
      exact (σ.forall_congr_left.trans (by simp)).symm
  obtain ⟨Φ, hΦ⟩ := exists_bialgEquiv_of_forall_exists v v' F.lieSpan_generators hv'
    (hH.forall_exists_wordDistribution_eq v v' fun M hM ↦ by
      obtain ⟨N, g, ht, he, hf⟩ := F.exists_partner F' f σ hroot hcoroot M hM
      refine ⟨N, g, ?_⟩
      rintro (l | i | i) x
      · exact ht l x
      · simpa [v, v'] using he (σ.symm i) x
      · simpa [v, v'] using hf (σ.symm i) x)
    (fun a ↦ (hH'.forall_exists_wordDistribution_eq v' v (fun M hM ↦ by
      obtain ⟨N, g, ht, he, hf⟩ := F'.exists_partner F f.symm σ.symm
        (fun i ↦ by rw [AddEquiv.symm_apply_eq, hroot, σ.apply_symm_apply])
        (fun i x ↦ by rw [← hcoroot, f.apply_symm_apply, σ.apply_symm_apply]) M hM
      refine ⟨N, g, ?_⟩
      rintro (l | i | i) x
      · have hl : (l.comp f.toAddMonoidHom).comp f.symm.toAddMonoidHom = l :=
          AddMonoidHom.ext fun z ↦ by simp
        have h := ht (l.comp f.toAddMonoidHom) x
        rw [hl] at h
        exact h
      · simpa [v, v'] using he i x
      · simpa [v, v'] using hf i x) a).imp fun _ h c ↦ (h c).symm)
  have hΦ' : ∀ s a, PointDerivation.toForm k H (v s) (Φ a) =
      PointDerivation.toForm k H' (v' s) a := fun s a ↦ by
    simpa using hΦ (FreeAlgebra.ι k s) a
  refine ⟨Φ, (key Φ).1 hΦ', fun Ψ hΨ ↦ DFunLike.ext _ _ fun a ↦ ?_⟩
  exact DFunLike.congr_fun (eq_of_forall_toForm_eq v v' F.lieSpan_generators
    (φ := (Ψ : H' →ₐc[k] H)) (ψ := (Φ : H' →ₐc[k] H)) ((key Ψ).2 hΨ) hΦ') a

end HopfAlgebra.TriangularFrame
