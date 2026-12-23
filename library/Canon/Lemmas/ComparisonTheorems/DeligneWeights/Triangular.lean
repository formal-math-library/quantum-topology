/-
Quasi-isomorphisms of products with triangular differentials.
-/
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Abel

/-!
# Products of modules with a triangular differential

The total complex of a multiple complex is a product of modules with a differential that is
triangular for each of the indices.  Such a product is exact when its diagonal parts are exact, and
a map of such products is a quasi-isomorphism when its diagonal parts are.  All degrees are taken
together here: a complex is a module with an endomorphism.

## Main definitions

* `ComparisonTheorems.DeligneWeights.IsQuasiIsoOn D D' f W W'`: the cone of the map `f`, restricted to the
  submodules `W` and `W'`, is exact.

## Main results

* `ComparisonTheorems.DeligneWeights.exists_eq_of_triangular`
* `ComparisonTheorems.DeligneWeights.isQuasiIsoOn_of_triangular`
-/

namespace ComparisonTheorems.DeligneWeights

universe u v v' v''

variable {k : Type u} [CommRing k]

/-- **A product with a triangular differential is exact when its diagonal parts are.** -/
theorem exists_eq_of_triangular {ι : Type*} [Preorder ι] [WellFoundedLT ι] {M : ι → Type v}
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] (D : (∀ i, M i) →ₗ[k] ∀ i, M i)
    (d : ∀ i, M i → M i) (W : ∀ i, Submodule k (M i))
    (hDD : ∀ x, (∀ i, x i ∈ W i) → D (D x) = 0)
    (hD : ∀ x i, (∀ j < i, x j = 0) → D x i = d i (x i))
    (hW : ∀ x, (∀ i, x i ∈ W i) → ∀ i, D x i ∈ W i)
    (h : ∀ i, ∀ a ∈ W i, d i a = 0 → ∃ b ∈ W i, d i b = a)
    {x : ∀ i, M i} (hx : ∀ i, x i ∈ W i) (hDx : D x = 0) :
    ∃ y, (∀ i, y i ∈ W i) ∧ D y = x := by
  classical
  have h' i (a : M i) : ∃ b ∈ W i, a ∈ W i → d i a = 0 → d i b = a := by
    by_cases ha : a ∈ W i ∧ d i a = 0
    · obtain ⟨b, hb, hab⟩ := h i a ha.1 ha.2
      exact ⟨b, hb, fun _ _ => hab⟩
    · exact ⟨0, zero_mem _, fun h₁ h₂ => (ha ⟨h₁, h₂⟩).elim⟩
  choose s hsW hs using h'
  let y : ∀ i, M i := WellFounded.fix (C := M) (wellFounded_lt (α := ι)) fun i g =>
    s i (x i - D (fun j => if hj : j < i then g j hj else 0) i)
  have hy i : y i = s i (x i - D (fun j => if j < i then y j else 0) i) := by
    refine (WellFounded.fix_eq _ _ i).trans ?_
    simp only [dite_eq_ite]
    rfl
  have hyW i : y i ∈ W i := by
    rw [hy]
    exact hsW _ _
  refine ⟨y, hyW, funext fun i => ?_⟩
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let z : ∀ j, M j := fun j => if j < i then y j else 0
    have hz : ∀ j < i, z j = y j := fun j hj => if_pos hj
    have hzi : z i = 0 := if_neg (lt_irrefl i)
    have hzW j : z j ∈ W j := by
      by_cases hj : j < i
      · rw [hz j hj]
        exact hyW j
      · rw [show z j = 0 from if_neg hj]
        exact zero_mem _
    have h₁ : D y i = D z i + d i (y i) := by
      have := hD (y - z) i fun j hj => by rw [Pi.sub_apply, hz j hj, sub_self]
      rw [map_sub, Pi.sub_apply, Pi.sub_apply, hzi, sub_zero] at this
      rw [← this, add_sub_cancel]
    have h₂ : ∀ j < i, (x - D z) j = 0 := fun j hj => by
      have := hD (y - z) j fun l hl => by rw [Pi.sub_apply, hz l (hl.trans hj), sub_self]
      rw [map_sub, Pi.sub_apply, Pi.sub_apply, hz j hj, sub_self, ih j hj] at this
      have h₀ : d j 0 = 0 := by
        have := hD 0 j fun _ _ => rfl
        rwa [map_zero, Pi.zero_apply, eq_comm] at this
      rw [Pi.sub_apply, this, h₀]
    have h₃ : d i ((x - D z) i) = 0 := by
      rw [← hD _ i h₂, map_sub, hDx, hDD z hzW, sub_zero, Pi.zero_apply]
    rw [h₁, hy i, hs i _ (sub_mem (hx i) (hW z hzW i)) h₃, add_sub_cancel]

/-- The map `f` of complexes, restricted to the submodules `W` and `W'`, is a **quasi-isomorphism**:
its cone is exact. -/
def IsQuasiIsoOn {M : Type v} {N : Type v'} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (D : M → M) (D' : N → N) (f : M → N) (W : Submodule k M) (W' : Submodule k N) :
    Prop :=
  ∀ a ∈ W, ∀ b ∈ W', D a = 0 → f a = D' b → ∃ v ∈ W, ∃ w ∈ W', D v = a ∧ D' w = b - f v

section

variable {ι : Type*} [Preorder ι] [WellFoundedLT ι] {M : ι → Type v} {N : ι → Type v'}
  [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] [∀ i, AddCommGroup (N i)] [∀ i, Module k (N i)]

/-- **A map of products with triangular differentials is a quasi-isomorphism when its diagonal
parts are.** -/
theorem isQuasiIsoOn_of_triangular {D : (∀ i, M i) →ₗ[k] ∀ i, M i} {D' : (∀ i, N i) →ₗ[k] ∀ i, N i}
    {f : (∀ i, M i) →ₗ[k] ∀ i, N i} {d : ∀ i, M i → M i} {d' : ∀ i, N i → N i} {g : ∀ i, M i → N i}
    {W : ∀ i, Submodule k (M i)} {W' : ∀ i, Submodule k (N i)}
    (hDD : ∀ x, (∀ i, x i ∈ W i) → D (D x) = 0) (hDD' : ∀ x, (∀ i, x i ∈ W' i) → D' (D' x) = 0)
    (hf : ∀ x, (∀ i, x i ∈ W i) → f (D x) = D' (f x))
    (hD : ∀ x i, (∀ j < i, x j = 0) → D x i = d i (x i))
    (hD' : ∀ x i, (∀ j < i, x j = 0) → D' x i = d' i (x i))
    (hfg : ∀ x i, (∀ j < i, x j = 0) → f x i = g i (x i))
    (hW : ∀ x, (∀ i, x i ∈ W i) → ∀ i, D x i ∈ W i)
    (hW' : ∀ x, (∀ i, x i ∈ W' i) → ∀ i, D' x i ∈ W' i)
    (hfW : ∀ x, (∀ i, x i ∈ W i) → ∀ i, f x i ∈ W' i)
    (h : ∀ i, IsQuasiIsoOn (d i) (d' i) (g i) (W i) (W' i)) :
    IsQuasiIsoOn D D' f (Submodule.pi Set.univ W) (Submodule.pi Set.univ W') := by
  classical
  intro a ha b hb hDa hab
  let F : (∀ i, M i × N i) →ₗ[k] ∀ i, M i := LinearMap.pi fun i =>
    LinearMap.fst k (M i) (N i) ∘ₗ LinearMap.proj i
  let G : (∀ i, M i × N i) →ₗ[k] ∀ i, N i := LinearMap.pi fun i =>
    LinearMap.snd k (M i) (N i) ∘ₗ LinearMap.proj i
  let E : (∀ i, M i × N i) →ₗ[k] ∀ i, M i × N i := LinearMap.pi fun i =>
    (LinearMap.proj i ∘ₗ D ∘ₗ F).prod (LinearMap.proj i ∘ₗ (f ∘ₗ F - D' ∘ₗ G))
  have hFE x : F (E x) = D (F x) := rfl
  have hGE x : G (E x) = f (F x) - D' (G x) := rfl
  obtain ⟨y, hy, hEy⟩ := exists_eq_of_triangular (M := fun i => M i × N i) E
    (fun i x => (d i x.1, g i x.1 - d' i x.2)) (fun i => (W i).prod (W' i))
    (fun x hx => funext fun i => Prod.ext
      (congrFun (hDD (F x) fun j => (hx j).1) i)
      (congrFun (show f (F (E x)) - D' (G (E x)) = 0 by
        rw [hFE, hGE, map_sub, hf (F x) fun j => (hx j).1, hDD' (G x) fun j => (hx j).2, sub_zero,
          sub_self]) i))
    (fun x i hx => Prod.ext (hD (F x) i fun j hj => congrArg Prod.fst (hx j hj))
      (congrArg₂ (· - ·) (hfg (F x) i fun j hj => congrArg Prod.fst (hx j hj))
        (hD' (G x) i fun j hj => congrArg Prod.snd (hx j hj))))
    (fun x hx i => ⟨hW (F x) (fun j => (hx j).1) i,
      sub_mem (hfW (F x) (fun j => (hx j).1) i) (hW' (G x) (fun j => (hx j).2) i)⟩)
    (fun i c hc h0 => by
      obtain ⟨v, hv, w, hw, hdv, hdw⟩ := h i c.1 hc.1 c.2 hc.2 (congrArg Prod.fst h0)
        (sub_eq_zero.1 (congrArg Prod.snd h0))
      have hs u : d' i u = D' (Pi.single i u) i := by
        rw [hD' _ i fun j hj => Pi.single_eq_of_ne hj.ne u, Pi.single_eq_same]
      refine ⟨(v, -w), ⟨hv, neg_mem hw⟩, Prod.ext hdv ?_⟩
      change g i v - d' i (-w) = c.2
      rw [hs, Pi.single_neg, map_neg, Pi.neg_apply, ← hs, hdw]
      abel)
    (x := fun i => (a i, b i)) (fun i => ⟨ha i trivial, hb i trivial⟩)
    (funext fun i => Prod.ext (congrFun hDa i) (by
      change f a i - D' b i = 0
      rw [hab, sub_self]))
  refine ⟨F y, fun i _ => (hy i).1, -G y, neg_mem fun i _ => (hy i).2, ?_, ?_⟩
  · rw [← hFE, hEy]
    rfl
  · have : f (F y) - D' (G y) = b := by
      rw [← hGE, hEy]
      rfl
    rw [map_neg, ← this]
    abel

/-- The same for complexes that are isomorphic to such products. -/
theorem isQuasiIsoOn_of_blocks {V : Type*} {V' : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup V'] [Module k V'] (e : V ≃ₗ[k] ∀ i, M i) (e' : V' ≃ₗ[k] ∀ i, N i) {D : V →ₗ[k] V}
    {D' : V' →ₗ[k] V'} {f : V →ₗ[k] V'} {d : ∀ i, M i → M i} {d' : ∀ i, N i → N i}
    {g : ∀ i, M i → N i} {U : Submodule k V} {U' : Submodule k V'} {W : ∀ i, Submodule k (M i)}
    {W' : ∀ i, Submodule k (N i)} (hU : ∀ x, x ∈ U ↔ ∀ i, e x i ∈ W i)
    (hU' : ∀ x, x ∈ U' ↔ ∀ i, e' x i ∈ W' i) (hDD : ∀ x, D (D x) = 0) (hDD' : ∀ x, D' (D' x) = 0)
    (hf : ∀ x, f (D x) = D' (f x)) (hD : ∀ x i, (∀ j < i, e x j = 0) → e (D x) i = d i (e x i))
    (hD' : ∀ x i, (∀ j < i, e' x j = 0) → e' (D' x) i = d' i (e' x i))
    (hfg : ∀ x i, e' (f x) i = g i (e x i)) (hDU : ∀ x ∈ U, D x ∈ U) (hDU' : ∀ x ∈ U', D' x ∈ U')
    (hfU : ∀ x ∈ U, f x ∈ U') (h : ∀ i, IsQuasiIsoOn (d i) (d' i) (g i) (W i) (W' i)) :
    IsQuasiIsoOn D D' f U U' := by
  have key := isQuasiIsoOn_of_triangular (D := e.toLinearMap ∘ₗ D ∘ₗ e.symm.toLinearMap)
    (D' := e'.toLinearMap ∘ₗ D' ∘ₗ e'.symm.toLinearMap)
    (f := e'.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap) (d := d) (d' := d') (g := g) (W := W)
    (W' := W') (fun x _ => by simp [hDD]) (fun x _ => by simp [hDD']) (fun x _ => by simp [hf])
    (fun x i hx => by simpa using hD (e.symm x) i (by simpa using hx))
    (fun x i hx => by simpa using hD' (e'.symm x) i (by simpa using hx))
    (fun x i hx => by simpa using hfg (e.symm x) i)
    (fun x hx => (hU _).1 (hDU (e.symm x) ((hU _).2 (by simpa using hx))))
    (fun x hx => (hU' _).1 (hDU' (e'.symm x) ((hU' _).2 (by simpa using hx))))
    (fun x hx => (hU' _).1 (hfU (e.symm x) ((hU _).2 (by simpa using hx)))) h
  intro a ha b hb hDa hab
  obtain ⟨v, hv, w, hw, hDv, hDw⟩ := key (e a) (fun i _ => (hU a).1 ha i) (e' b)
    (fun i _ => (hU' b).1 hb i) (by simp [hDa]) (by simp [hab])
  exact ⟨e.symm v, (hU _).2 fun i => by simpa using hv i trivial, e'.symm w,
    (hU' _).2 fun i => by simpa using hw i trivial, e.injective (by simpa using hDv),
    e'.injective (by simpa using hDw)⟩

end

section

variable {M : Type v} {N : Type v'} {P : Type v''} [AddCommGroup M] [Module k M] [AddCommGroup N]
  [Module k N] [AddCommGroup P] [Module k P] {D : M →ₗ[k] M} {D' : N →ₗ[k] N} {D'' : P →ₗ[k] P}
  {f : M →ₗ[k] N} {g : N →ₗ[k] P} {W : Submodule k M} {W' : Submodule k N} {W'' : Submodule k P}

/-- The composite of two quasi-isomorphisms is one. -/
theorem IsQuasiIsoOn.comp (hg : IsQuasiIsoOn D' D'' g W' W'') (hf : IsQuasiIsoOn D D' f W W')
    (hfD : ∀ x ∈ W, f (D x) = D' (f x)) (hgD : ∀ x ∈ W', g (D' x) = D'' (g x))
    (hfW : ∀ x ∈ W, f x ∈ W') (hgW : ∀ x ∈ W', g x ∈ W'') : IsQuasiIsoOn D D'' (g ∘ₗ f) W W'' := by
  intro a ha c hc hDa hac
  obtain ⟨b, hb, w, hw, hDb, hDw⟩ :=
    hg (f a) (hfW a ha) c hc (by rw [← hfD a ha, hDa, map_zero]) hac
  obtain ⟨v, hv, u, hu, hDv, hDu⟩ := hf a ha b hb hDa hDb.symm
  refine ⟨v, hv, w + g u, add_mem hw (hgW u hu), hDv, ?_⟩
  rw [map_add, hDw, ← hgD u hu, hDu, map_sub, LinearMap.comp_apply]
  abel

/-- A surjective map with an exact kernel is a quasi-isomorphism. -/
theorem isQuasiIsoOn_of_surjective (hfD : ∀ x, f (D x) = D' (f x)) (hDD : ∀ x, D (D x) = 0)
    (hDW : ∀ x ∈ W, D x ∈ W) (hf : ∀ y ∈ W', ∃ x ∈ W, f x = y)
    (h : ∀ x ∈ W, D x = 0 → f x = 0 → ∃ y ∈ W, f y = 0 ∧ D y = x) : IsQuasiIsoOn D D' f W W' := by
  intro a ha y hy hDa hab
  obtain ⟨b, hb, rfl⟩ := hf y hy
  obtain ⟨n, hn, hfn, hDn⟩ := h (a - D b) (sub_mem ha (hDW b hb))
    (by rw [map_sub, hDa, hDD, sub_zero]) (by rw [map_sub, hfD, hab, sub_self])
  exact ⟨b + n, add_mem hb hn, 0, zero_mem _, by rw [map_add, hDn, add_sub_cancel], by
    rw [map_zero, map_add, hfn, add_zero, sub_self]⟩

/-- A quasi-isomorphism of filtered complexes, for the whole complexes and for one step of the
filtrations, respects the classes that come from this step. -/
theorem IsQuasiIsoOn.mem_sup_range_iff
    (h : IsQuasiIsoOn D D' f (⊤ : Submodule k M) (⊤ : Submodule k N))
    (hW : IsQuasiIsoOn D D' f W W') (hfD : ∀ x, f (D x) = D' (f x)) (hDD : ∀ x, D' (D' x) = 0)
    (hfW : ∀ x ∈ W, f x ∈ W')
    {z : M} (hz : D z = 0) : f z ∈ W' ⊔ LinearMap.range D' ↔ z ∈ W ⊔ LinearMap.range D := by
  constructor
  · intro hfz
    obtain ⟨w, hw, -, ⟨u, rfl⟩, hwu⟩ := Submodule.mem_sup.1 hfz
    have hDw : D' w = 0 := by
      rw [eq_sub_of_add_eq hwu, map_sub, hDD, ← hfD, hz, map_zero, sub_zero]
    obtain ⟨v, hv, t, -, hDv, ht⟩ := hW 0 (zero_mem _) w hw (map_zero _) (by rw [map_zero, hDw])
    obtain ⟨s, -, -, -, hs, -⟩ := h (z - v) trivial (t + u) trivial
      (by rw [map_sub, hz, hDv, sub_zero]) (by rw [map_sub, map_add, ht, ← hwu]; abel)
    exact Submodule.mem_sup.2 ⟨v, hv, _, ⟨s, rfl⟩, by rw [hs, add_sub_cancel]⟩
  · intro hz
    obtain ⟨w, hw, -, ⟨u, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hz
    exact Submodule.mem_sup.2 ⟨f w, hfW w hw, _, ⟨f u, rfl⟩, by rw [← hfD, map_add]⟩

/-- The part of a complex that the **canonical truncation** to the degrees `≤ m` keeps, for the
projections `π m` to these degrees. -/
def truncated (D : M →ₗ[k] M) (π : ℤ → M →ₗ[k] M) (m : ℤ) : Submodule k M where
  carrier := {x | π m x = x ∧ π m (D x) = D x}
  zero_mem' := by simp
  add_mem' := fun ⟨h, h'⟩ ⟨k, k'⟩ => ⟨by rw [map_add, h, k], by rw [map_add, map_add, h', k']⟩
  smul_mem' c _ := fun ⟨h, h'⟩ => ⟨by rw [map_smul, h], by rw [map_smul, map_smul, h']⟩

/-- Quasi-isomorphisms respect the canonical truncations. -/
theorem IsQuasiIsoOn.truncated
    (h : IsQuasiIsoOn D D' f (⊤ : Submodule k M) (⊤ : Submodule k N)) {π : ℤ → M →ₗ[k] M}
    {π' : ℤ → N →ₗ[k] N} (hπ : ∀ i j, j ≤ i → ∀ x, π i (π j x) = π j x)
    (hπ' : ∀ i j, j ≤ i → ∀ x, π' i (π' j x) = π' j x) (hDπ : ∀ i x, D (π i x) = π (i + 1) (D x))
    (hDπ' : ∀ i x, D' (π' i x) = π' (i + 1) (D' x)) (hfπ : ∀ i x, f (π i x) = π' i (f x)) (m : ℤ) :
    IsQuasiIsoOn D D' f (DeligneWeights.truncated D π m) (DeligneWeights.truncated D' π' m) := by
  intro a ha b hb hDa hab
  obtain ⟨v, -, w, -, hDv, hDw⟩ := h a trivial b trivial hDa hab
  have hv : D (π m v) = a := by
    rw [hDπ, hDv, ← ha.1, hπ _ _ (by omega)]
  have hw : D' (π' (m - 1) w) = b - f (π m v) := by
    rw [hDπ', sub_add_cancel, hDw, map_sub, hb.1, hfπ]
  refine ⟨π m v, ⟨hπ _ _ le_rfl v, by rw [hv, ha.1]⟩, π' (m - 1) w,
    ⟨hπ' _ _ (by omega) w, ?_⟩, hv, hw⟩
  rw [hw, map_sub, hb.1, hfπ, hπ' _ _ le_rfl]

end

end ComparisonTheorems.DeligneWeights
