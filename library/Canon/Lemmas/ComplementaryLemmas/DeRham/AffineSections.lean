import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Sections over affine opens of the sheaf of a localizing presheaf

Let a presheaf on a scheme have modules over the functions as values, such that over every affine
open the restriction to a principal open is the localization. Then over affine opens the sheaf
associated with the presheaf has the same sections as the presheaf.

## Main results

* `ComplementaryLemmas.DeRham.exists_forall_eq_of_span_eq_top`: elements of the localizations of a module
  glue.
* `ComplementaryLemmas.DeRham.bijective_of_isLocallyBijective`: the statement above.
-/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

universe u

namespace ComplementaryLemmas.DeRham

/-- Elements of the localizations of a module at finitely many generators of the unit ideal that
agree on the overlaps come from an element of the module. -/
theorem exists_forall_eq_of_span_eq_top {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Finite ι] {f : ι → R} (hf : Ideal.span (Set.range f) = ⊤) {N : ι → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] (u : ∀ i, M →ₗ[R] N i)
    (hN : ∀ i, IsSMulRegular (N i) (f i)) (hu : ∀ i y, ∃ (n : ℕ) (x : M), u i x = f i ^ n • y)
    (y : ∀ i, N i) (hy : ∀ i j (a : R) x x', u i x = a • y i → u j x' = a • y j →
      ∃ n : ℕ, (f i * f j) ^ n • (x - x') = 0) : ∃ x, ∀ i, u i x = y i := by
  have := Fintype.ofFinite ι
  -- numerators with a common exponent
  choose n z hz using fun i => hu i (y i)
  let N₀ := Finset.univ.sup n
  have hz' (i) : u i (f i ^ (N₀ - n i) • z i) = f i ^ N₀ • y i := by
    rw [map_smul, hz, smul_smul, ← pow_add, Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ i))]
  -- they agree after multiplication by a power of `f i * f j`
  choose m hm using fun i j => hy i j (f i ^ N₀ * f j ^ N₀)
    (f j ^ N₀ • f i ^ (N₀ - n i) • z i) (f i ^ N₀ • f j ^ (N₀ - n j) • z j)
    (by rw [map_smul, hz', smul_smul, mul_comm]) (by rw [map_smul, hz', smul_smul])
  let L := Finset.univ.sup fun i => Finset.univ.sup (m i)
  have hL (i j) : m i j ≤ L := (Finset.le_sup (Finset.mem_univ j)).trans
    (Finset.le_sup (f := fun i => Finset.univ.sup (m i)) (Finset.mem_univ i))
  let a (i) := f i ^ L • f i ^ (N₀ - n i) • z i
  have ha (i j) : f j ^ (L + N₀) • a i = f i ^ (L + N₀) • a j := by
    have h := congrArg ((f i * f j) ^ (L - m i j) • ·) (hm i j)
    rw [smul_zero, smul_smul, pow_sub_mul_pow _ (hL i j), smul_sub, sub_eq_zero, smul_smul,
      smul_smul, smul_smul, smul_smul] at h
    simp only [a, smul_smul]
    convert h using 2 <;> ring
  have hu' (i) : u i (a i) = f i ^ (L + N₀) • y i := by
    rw [map_smul, hz', smul_smul, pow_add]
  -- a partition of unity
  have hspan : (1 : R) ∈ Ideal.span (Set.range fun i => f i ^ (L + N₀)) := by
    have := Ideal.span_pow_eq_top _ hf (L + N₀)
    rw [← Set.range_comp] at this
    exact this ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hspan
  refine ⟨∑ j, c j • a j, fun i => ((hN i).pow (L + N₀)) ?_⟩
  change f i ^ (L + N₀) • u i _ = f i ^ (L + N₀) • y i
  rw [← hu', ← map_smul, Finset.smul_sum]
  refine congrArg (u i) ?_
  calc ∑ j, f i ^ (L + N₀) • c j • a j = ∑ j, (c j * f j ^ (L + N₀)) • a i :=
        Finset.sum_congr rfl fun j _ => by rw [smul_comm, ← ha, smul_smul]
    _ = a i := by rw [← Finset.sum_smul, hc, one_smul]

variable {E : Type u} [CommRing E] {X : Scheme.{u}} {P : X.Opensᵒᵖ ⥤ ModuleCat.{u} E}
  [∀ V : X.Opens, Module Γ(X, V) (P.obj (op V))]
  (hsmul : ∀ {V W : X.Opens} (h : W ≤ V) (a : Γ(X, V)) (x : P.obj (op V)),
    (P.map (homOfLE h).op).hom (a • x) =
      X.presheaf.map (homOfLE h).op a • (P.map (homOfLE h).op).hom x)
  (hsurj : ∀ {V : X.Opens} (_ : IsAffineOpen V) (f : Γ(X, V)) (y : P.obj (op (X.basicOpen f))),
    ∃ (n : ℕ) (x : P.obj (op V)), (P.map (homOfLE (X.basicOpen_le f)).op).hom x =
      X.presheaf.map (homOfLE (X.basicOpen_le f)).op f ^ n • y)
  (hker : ∀ {V : X.Opens} (_ : IsAffineOpen V) (f : Γ(X, V)) (x : P.obj (op V)),
    (P.map (homOfLE (X.basicOpen_le f)).op).hom x = 0 → ∃ n : ℕ, f ^ n • x = 0)
  {F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} E)} (η : P ⟶ F.obj)
  [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) η] {U : X.Opens} (hU : IsAffineOpen U)

include hker hU

/-- Over an affine open a locally injective map of a localizing presheaf is injective. -/
theorem injective_of_isLocallyInjective : Function.Injective (η.app (op U)).hom := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have hcov := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X) η x 0
    (hx.trans (map_zero (η.app (op U)).hom).symm)
  have hspan : Ideal.span {f : Γ(X, U) | ∃ n : ℕ, f ^ n • x = 0} = ⊤ := by
    rw [← hU.self_le_iSup_basicOpen_iff]
    intro t ht
    obtain ⟨V, i, hi, htV⟩ := hcov t ht
    obtain ⟨f, hfV, htf⟩ := hU.exists_basicOpen_le ⟨t, htV⟩ ht
    refine Opens.mem_iSup.2 ⟨⟨f, hker hU f x ?_⟩, htf⟩
    have h : (P.map i.op).hom x = 0 := hi.trans (map_zero (P.map i.op).hom)
    rw [← homOfLE_comp hfV i.le, op_comp, P.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
    exact (congrArg _ h).trans (map_zero _)
  exact (Submodule.mem_bot Γ(X, U)).1 (Submodule.mem_of_span_eq_top_of_smul_pow_mem ⊥ _ hspan x
    fun f => f.2.imp fun n hn => (Submodule.mem_bot _).2 hn)

include hsmul hsurj

/-- **Over affine opens a localizing presheaf has the sections of its sheaf**: a locally bijective
map of a localizing presheaf to a sheaf is bijective over an affine open. -/
theorem bijective_of_isLocallyBijective
    [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) η] :
    Function.Bijective (η.app (op U)).hom := by
  refine ⟨injective_of_isLocallyInjective hker η hU, fun y => ?_⟩
  have hcov := Presheaf.imageSieve_mem (Opens.grothendieckTopology X) η y
  have hspan : Ideal.span {f : Γ(X, U) | ∃ z : P.obj (op (X.basicOpen f)), (η.app _).hom z =
      (F.obj.map (homOfLE (X.basicOpen_le f)).op).hom y} = ⊤ := by
    rw [← hU.self_le_iSup_basicOpen_iff]
    intro t ht
    obtain ⟨V, i, ⟨z, hz⟩, htV⟩ := hcov t ht
    obtain ⟨f, hfV, htf⟩ := hU.exists_basicOpen_le ⟨t, htV⟩ ht
    refine Opens.mem_iSup.2 ⟨⟨f, (P.map (homOfLE hfV).op).hom z, ?_⟩, htf⟩
    refine (NatTrans.naturality_apply η (homOfLE hfV).op z).trans ((congrArg _ hz).trans ?_)
    change ((F.obj.map i.op ≫ F.obj.map (homOfLE hfV).op).hom) y = _
    rw [← F.obj.map_comp]
    rfl
  obtain ⟨s, hs, hs'⟩ := (Ideal.span_eq_top_iff_finite _).1 hspan
  choose z hz using fun i : s => hs i.2
  let (i : s) : Module Γ(X, U) (P.obj (op (X.basicOpen i.1))) :=
    Module.compHom (P.obj (op (X.basicOpen i.1)))
      (X.presheaf.map (homOfLE (X.basicOpen_le i.1)).op).hom
  let u (i : s) : P.obj (op U) →ₗ[Γ(X, U)] P.obj (op (X.basicOpen i.1)) :=
    { toFun := (P.map (homOfLE (X.basicOpen_le i.1)).op).hom
      map_add' := map_add _
      map_smul' := hsmul (X.basicOpen_le i.1) }
  have hres {V W W' : X.Opens} (h : W ≤ V) (h' : W' ≤ W) (x : P.obj (op V)) :
      (P.map (homOfLE h').op).hom ((P.map (homOfLE h).op).hom x) =
        (P.map (homOfLE (h'.trans h)).op).hom x := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← P.map_comp]
    rfl
  have hreg (i : s) : IsSMulRegular (P.obj (op (X.basicOpen i.1))) i.1 := fun a b h =>
    have hi : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le i.1)).op i.1) :=
      RingedSpace.isUnit_res_basicOpen X.toRingedSpace i.1
    hi.isSMulRegular (P.obj (op (X.basicOpen i.1))) h
  -- the local preimages agree on overlaps
  have hov (i j : s) (a : Γ(X, U)) (x x' : P.obj (op U)) (hx : u i x = a • z i)
      (hx' : u j x' = a • z j) : ∃ n : ℕ, (i.1 * j.1) ^ n • (x - x') = 0 := by
    have hi : X.basicOpen (i.1 * j.1) ≤ X.basicOpen i.1 :=
      (X.basicOpen_mul _ _).trans_le inf_le_left
    have hj : X.basicOpen (i.1 * j.1) ≤ X.basicOpen j.1 :=
      (X.basicOpen_mul _ _).trans_le inf_le_right
    have h : (P.map (homOfLE hi).op).hom (z i) = (P.map (homOfLE hj).op).hom (z j) := by
      refine injective_of_isLocallyInjective hker η (hU.basicOpen (i.1 * j.1)) ?_
      refine (NatTrans.naturality_apply η (homOfLE hi).op (z i)).trans
        (Eq.trans ?_ (NatTrans.naturality_apply η (homOfLE hj).op (z j)).symm)
      refine (congrArg _ (hz i)).trans (Eq.trans ?_ (congrArg _ (hz j)).symm)
      change (F.obj.map _ ≫ F.obj.map _).hom y = (F.obj.map _ ≫ F.obj.map _).hom y
      rw [← F.obj.map_comp, ← F.obj.map_comp]
      rfl
    refine hker hU _ _ ?_
    rw [map_sub, sub_eq_zero, ← hres (X.basicOpen_le _) hi, ← hres (X.basicOpen_le _) hj]
    refine (congrArg _ hx).trans (Eq.trans ?_ (congrArg _ hx').symm)
    refine (hsmul hi _ _).trans (Eq.trans ?_ (hsmul hj _ _).symm)
    rw [h]
    refine congrArg (· • _) ?_
    change (X.presheaf.map _ ≫ X.presheaf.map _).hom a =
      (X.presheaf.map _ ≫ X.presheaf.map _).hom a
    rw [← X.presheaf.map_comp, ← X.presheaf.map_comp]
    rfl
  obtain ⟨x, hx⟩ := exists_forall_eq_of_span_eq_top (f := fun i : s => i.1)
    (by rwa [Subtype.range_coe_subtype]) u hreg (fun i y => by
      obtain ⟨n, x, hx⟩ := hsurj hU i.1 y
      exact ⟨n, x, hx.trans (by rw [← map_pow]; rfl)⟩) z hov
  refine ⟨x, TopCat.Sheaf.eq_of_locally_eq' F (fun i : s => X.basicOpen i.1) U
    (fun i => homOfLE (X.basicOpen_le i.1)) (hU.self_le_iSup_basicOpen_iff.2 hs') _ _ fun i => ?_⟩
  refine (NatTrans.naturality_apply η (homOfLE (X.basicOpen_le i.1)).op x).symm.trans ?_
  exact (congrArg _ (hx i)).trans (hz i)

end ComplementaryLemmas.DeRham
