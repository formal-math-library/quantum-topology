import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.CoordinateRestriction
import Canon.Lemmas.ClassicalLanglands.Koszul.ShortExact
import Canon.Lemmas.ClassicalLanglands.SixOperations.TermsIn
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Relative de Rham cohomology of holonomic modules

Let `Φ` be a frame of rank `n` on `D` over `R` with coordinates and let `M` be a `D`-module with
`d` further coordinates and derivations that are `D`-linear and satisfy the relations of the Weyl
algebra, as a module on a product with a chart in `d` coordinates is. If a filtration of `M` moved
one step by all of these has growth `n + d`, as one of a holonomic module has, the de Rham complex
along the `d` derivations has holonomic cohomology: this is the direct image along the projection.

## Main results

* `DifferentialFrame.HasGrowth.hasFibreGrowth`: modules on the product have such growth.
* `DifferentialFrame.hasCharDimLE_homology_koszulComplex`
-/

noncomputable section

open CategoryTheory Module

universe v

namespace DifferentialFrame

variable {k R D : Type*} [Field k] [CommRing R] [Algebra k R] [Ring D] [Algebra k D] {n : ℕ}
  {Φ : DifferentialFrame R D n} {σ : Type*} {g : σ → R} {d : ℕ}

variable (k Φ g) in
/-- A filtration moved one step by the generators, by the derivations of the frame and by `d`
further coordinates and derivations grows like the power `n + d`. -/
def HasFibreGrowth {M : Type*} [AddCommGroup M] [Module k M] [Module D M]
    (X T : Fin d → (M →ₗ[D] M)) : Prop :=
  ∃ (F : ℕ → Submodule k M) (c : ℕ), Φ.IsGrowthFiltration k g F ∧
    (∀ l j, ∀ m ∈ F j, X l m ∈ F (j + 1)) ∧ (∀ l j, ∀ m ∈ F j, T l m ∈ F (j + 1)) ∧
    ∀ j, finrank k (F j) ≤ c * (j + 1) ^ (n + d)

section Step

variable {M N : Type*} [AddCommGroup M] [Module k M] [Module D M] [IsScalarTower k D M]
  [AddCommGroup N] [Module k N] [Module D N] [IsScalarTower k D N]
  {X T : Fin (d + 1) → (M →ₗ[D] M)} {X' T' : Fin d → (N →ₗ[D] N)}

/-- The coordinate and the derivation of the last index. -/
def lastWeylAction (h : ∀ m, T (Fin.last d) (X (Fin.last d) m) =
      X (Fin.last d) (T (Fin.last d) m) + m) : WeylAction k 1 M where
  X _ := (X (Fin.last d)).restrictScalars k
  D _ := (T (Fin.last d)).restrictScalars k
  commute_X _ _ := Commute.refl _
  commute_D _ _ := Commute.refl _
  commutator i j := by
    rw [if_pos (Subsingleton.elim i j)]
    exact LinearMap.ext fun m => sub_eq_iff_eq_add'.2 (h m)

variable [CharZero k]

omit [Algebra k R] in
/-- The kernel of the last derivation grows one power slower. -/
theorem HasFibreGrowth.of_injective (hM : Φ.HasFibreGrowth k g X T)
    (h : ∀ m, T (Fin.last d) (X (Fin.last d) m) = X (Fin.last d) (T (Fin.last d) m) + m)
    (ι : N →ₗ[D] M) (hι : Function.Injective ι) (hker : ∀ m, T (Fin.last d) (ι m) = 0)
    (hX : ∀ l m, ι (X' l m) = X l.castSucc (ι m))
    (hT : ∀ l m, ι (T' l m) = T l.castSucc (ι m)) : Φ.HasFibreGrowth k g X' T' := by
  obtain ⟨F, c, hF, hFX, hFT, hc⟩ := hM
  let W : WeylAction k 1 M := lastWeylAction h
  have hW : W.IsFiltration F :=
    ⟨hF.mono, hF.finite, fun _ => hFX _, fun _ => hFT _, hF.exhaustive⟩
  let ι' : N →ₗ[k] M := ι.restrictScalars k
  refine ⟨fun j => (F j).comap ι', c * 2 ^ (n + d + 1),
    ⟨fun a b hab => Submodule.comap_mono (hF.mono hab), fun j => ?_, fun s j m hm => ?_,
      fun i j m hm => ?_, fun m => hF.exhaustive _⟩,
    fun l j m hm => ?_, fun l j m hm => ?_, fun j => ?_⟩
  · have := hF.finite j
    exact Module.Finite.of_injective (ι'.restrict (q := F j) fun _ hm => hm)
      fun a b e => Subtype.ext (hι (congrArg Subtype.val e :))
  · change ι (Φ.coeff (g s) • m) ∈ F (j + 1)
    rw [map_smul]
    exact hF.coeff_mem s j _ hm
  · change ι (Φ.op i • m) ∈ F (j + 1)
    rw [map_smul]
    exact hF.op_mem i j _ hm
  · change ι (X' l m) ∈ F (j + 1)
    rw [hX]
    exact hFX _ j _ hm
  · change ι (T' l m) ∈ F (j + 1)
    rw [hT]
    exact hFT _ j _ hm
  · exact (hW.fourier 0).finrank_comap_le (e := n + d) hc 0 hι (fun m => by
      rw [WeylAction.fourier_X_self]
      exact hker m) j

omit [Algebra k R] in
/-- The cokernel of the last derivation grows one power slower. -/
theorem HasFibreGrowth.of_surjective (hM : Φ.HasFibreGrowth k g X T)
    (h : ∀ m, T (Fin.last d) (X (Fin.last d) m) = X (Fin.last d) (T (Fin.last d) m) + m)
    (π : M →ₗ[D] N) (hπ : Function.Surjective π) (hker : ∀ m, π (T (Fin.last d) m) = 0)
    (hX : ∀ l m, π (X l.castSucc m) = X' l (π m))
    (hT : ∀ l m, π (T l.castSucc m) = T' l (π m)) : Φ.HasFibreGrowth k g X' T' := by
  obtain ⟨F, c, hF, hFX, hFT, hc⟩ := hM
  let W : WeylAction k 1 M := lastWeylAction h
  have hW : W.IsFiltration F :=
    ⟨hF.mono, hF.finite, fun _ => hFX _, fun _ => hFT _, hF.exhaustive⟩
  let π' : M →ₗ[k] N := π.restrictScalars k
  refine ⟨fun j => (F j).map π', c * 2 ^ (n + d + 1),
    ⟨fun a b hab => Submodule.map_mono (hF.mono hab),
      fun j => have := hF.finite j; inferInstance, ?_, ?_, fun m => ?_⟩, ?_, ?_, fun j => ?_⟩
  · rintro s j _ ⟨m, hm, rfl⟩
    exact ⟨_, hF.coeff_mem s j m hm, π.map_smul _ m⟩
  · rintro i j _ ⟨m, hm, rfl⟩
    exact ⟨_, hF.op_mem i j m hm, π.map_smul _ m⟩
  · obtain ⟨m, rfl⟩ := hπ m
    exact (hF.exhaustive m).imp fun j hj => ⟨m, hj, rfl⟩
  · rintro l j _ ⟨m, hm, rfl⟩
    exact ⟨_, hFX _ j m hm, hX l m⟩
  · rintro l j _ ⟨m, hm, rfl⟩
    exact ⟨_, hFT _ j m hm, hT l m⟩
  · exact (hW.fourier 0).finrank_map_le (e := n + d) hc 0 (fun m => by
      rw [WeylAction.fourier_X_self]
      exact hker m) j

end Step

omit [Algebra k R] [Algebra k D] in
/-- A module of growth `n + d` over a frame on the product, whose derivations restrict to those
of `Φ` and to `T`, and whose coordinates act as `X`, has fibre growth. -/
theorem HasGrowth.hasFibreGrowth [Finite σ] {R' D' σ' : Type*} [CommRing R'] [Algebra k R']
    [Ring D'] [Algebra k D'] {N : ℕ} {Φ' : DifferentialFrame R' D' N} {g' : σ' → R'}
    {M : Type*} [AddCommGroup M] [Module k M] [Module D M] [Module D' M] [IsScalarTower k D' M]
    (hk' : ∀ c, Φ'.coeff (algebraMap k R' c) = algebraMap k D' c)
    (hg' : Algebra.adjoin k (Set.range g') = ⊤) (h : Φ'.HasGrowth k g' M (n + d))
    (φ : R → R') (hcoeff : ∀ r (m : M), Φ.coeff r • m = Φ'.coeff (φ r) • m)
    (e₀ : Fin n → Fin N) (hop : ∀ i (m : M), Φ.op i • m = Φ'.op (e₀ i) • m)
    (y : Fin d → R') (e : Fin d → Fin N) {X T : Fin d → (M →ₗ[D] M)}
    (hX : ∀ l m, X l m = Φ'.coeff (y l) • m) (hT : ∀ l m, T l m = Φ'.op (e l) • m) :
    Φ.HasFibreGrowth k g X T := by
  have := Fintype.ofFinite σ
  obtain ⟨F, c, hF, hc⟩ := h
  choose a ha using hF.exists_coeff_mem hk' hg'
  let b := Finset.univ.sup (fun l => a (y l)) + Finset.univ.sup (fun s => a (φ (g s))) + 1
  have hstep : ∀ j, b * (j + 1) = b * j + b := fun j => Nat.mul_succ b j
  refine ⟨fun j => F (b * j), c * b ^ (n + d), ⟨fun p q hpq => hF.mono (Nat.mul_le_mul_left _ hpq),
    fun j => hF.finite _, fun s j m hm => ?_, fun i j m hm => ?_, fun m => ?_⟩,
    fun l j m hm => ?_, fun l j m hm => ?_, fun j => (hc _).trans ?_⟩
  · rw [hcoeff]
    have := Finset.le_sup (f := fun s => a (φ (g s))) (Finset.mem_univ s)
    exact hF.mono (by rw [hstep]; omega) (ha _ _ m hm)
  · rw [hop]
    exact hF.mono (by rw [hstep]; omega) (hF.op_mem _ _ m hm)
  · exact (hF.exhaustive m).imp fun j hj => hF.mono (Nat.le_mul_of_pos_left j (by omega)) hj
  · rw [hX]
    have := Finset.le_sup (f := fun l => a (y l)) (Finset.mem_univ l)
    exact hF.mono (by rw [hstep]; omega) (ha _ _ m hm)
  · rw [hT]
    exact hF.mono (by rw [hstep]; omega) (hF.op_mem _ _ m hm)
  · rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
      have : 1 ≤ b := Nat.le_add_left 1 _
      rw [Nat.mul_add b j 1, mul_one]
      omega) _)

variable [CharZero k] [Finite σ]
  (hk : ∀ c, Φ.coeff (algebraMap k R c) = algebraMap k D c) (x : Fin n → R)
  (hx : ∀ i j, Φ.der i (x j) = if i = j then 1 else 0)
  (hg : Algebra.adjoin k (Set.range g) = ⊤)
  {M : Type v} [AddCommGroup M] [Module k M] [Module D M] [IsScalarTower k D M]
  {X T : Fin d → (M →ₗ[D] M)}

include hk hx hg

/-- **Direct image along a projection**: the de Rham complex along `d` derivations of a module
whose growth is `n + d` has cohomology with characteristic variety of dimension at most `n`. -/
theorem hasCharDimLE_homology_koszulComplex (hTT : ∀ a b m, T a (T b m) = T b (T a m))
    (hTX : ∀ a b m, T a (X b m) = X b (T a m) + if a = b then m else 0)
    (hM : Φ.HasFibreGrowth k g X T)
    (hc : ∀ a b, ModuleCat.ofHom (T a) ≫ ModuleCat.ofHom (T b) =
      ModuleCat.ofHom (T b) ≫ ModuleCat.ofHom (T a)) (i : ℤ) :
    Φ.HasCharDimLE ((CochainComplex.koszulComplex d (fun l => ModuleCat.ofHom (T l)) hc).homology i :
      ModuleCat.{v} D) n := by
  have : Algebra.FiniteType k R :=
    ⟨(Set.finite_range g).toFinset, by rw [Set.Finite.coe_toFinset, hg]⟩
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  let S : ObjectProperty (ModuleCat.{v} D) := fun N => Φ.HasCharDimLE N n
  have : S.IsClosedUnderIsomorphisms :=
    ⟨fun e h => h.of_surjective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2⟩
  have : S.IsClosedUnderKernels := by
    constructor
    rintro K ⟨f, c, hc, hM, -⟩
    have : Mono c.ι := Limits.mono_of_isLimit_fork hc
    exact hM.of_injective c.ι.hom ((ModuleCat.mono_iff_injective c.ι).1 ‹_›)
  have : S.IsClosedUnderCokernels := by
    constructor
    rintro K ⟨f, c, hc, -, hM⟩
    have : Epi c.π := Limits.epi_of_isColimit_cofork hc
    exact hM.of_surjective c.π.hom ((ModuleCat.epi_iff_surjective c.π).1 ‹_›)
  have : S.IsClosedUnderExtensions := ⟨fun hE h₁ h₃ =>
    h₁.of_exact h₃ _ hE.moduleCat_injective_f _ hE.moduleCat_surjective_g
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hE.exact)⟩
  have hzero : ∀ {N : ModuleCat.{v} D}, Limits.IsZero N → S N := fun {N} hN => by
    have : Subsingleton N := ModuleCat.subsingleton_of_isZero hN
    let := Module.compHom N (algebraMap k D)
    have : IsScalarTower k D N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    exact HasGrowth.hasCharDimLE hk x hx hg (M := N) ⟨fun _ => ⊥, 0, ⟨fun _ _ _ => le_rfl,
      fun _ => inferInstance, fun _ _ m _ => by simp [Subsingleton.elim m 0],
      fun _ _ m _ => by simp [Subsingleton.elim m 0], fun m => ⟨0, Subsingleton.elim m 0⟩⟩,
      fun _ => by simp⟩
  have : S.ContainsZero := ⟨⟨_, Limits.isZero_zero _, hzero (Limits.isZero_zero _)⟩⟩
  let := HasDerivedCategory.standard (ModuleCat.{v} D)
  suffices ∀ (d : ℕ) (M : Type v) [AddCommGroup M] [Module k M] [Module D M]
      [IsScalarTower k D M] (X T : Fin d → (M →ₗ[D] M))
      (_ : ∀ a b m, T a (T b m) = T b (T a m))
      (_ : ∀ a b m, T a (X b m) = X b (T a m) + if a = b then m else 0)
      (_ : Φ.HasFibreGrowth k g X T) (hc : ∀ a b, ModuleCat.ofHom (T a) ≫ ModuleCat.ofHom (T b) =
        ModuleCat.ofHom (T b) ≫ ModuleCat.ofHom (T a)),
      DerivedCategory.homologyIn S (DerivedCategory.Q.obj
        (CochainComplex.koszulComplex d (fun l => ModuleCat.ofHom (T l)) hc)) from
    S.prop_of_iso ((DerivedCategory.homologyFunctorFactors _ i).app _)
      (this d M X T hTT hTX hM hc i)
  intro d
  induction d with
  | zero =>
    intro M _ _ _ _ X T _ _ hM hc
    obtain ⟨F, c, hF, -, -, hb⟩ := hM
    refine DerivedCategory.homologyIn_Q_obj S fun j => ?_
    by_cases hj : j = 0
    · exact S.prop_of_iso (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
        (ModuleCat.of D M) j hj).symm (HasGrowth.hasCharDimLE hk x hx hg (M := M) ⟨F, c, hF, hb⟩)
    · exact hzero (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ j hj)
  | succ d ih =>
    intro M _ _ _ _ X T hTT hTX hM hc
    let t := T (Fin.last d)
    let K := LinearMap.ker t
    let I := LinearMap.range t
    have htX : ∀ (l : Fin d) m, t (X l.castSucc m) = X l.castSucc (t m) := fun l m =>
      (hTX _ _ m).trans (by rw [if_neg (Fin.castSucc_lt_last l).ne', add_zero])
    have htT : ∀ (l : Fin d) m, t (T l.castSucc m) = T l.castSucc (t m) := fun l m => hTT _ _ m
    have hlast : ∀ m, t (X (Fin.last d) m) = X (Fin.last d) (t m) + m := fun m =>
      (hTX _ _ m).trans (by rw [if_pos rfl])
    have hK : ∀ (A : M →ₗ[D] M), (∀ m, t (A m) = A (t m)) → ∀ m ∈ K, A m ∈ K :=
      fun A hA m hm => by
        rw [LinearMap.mem_ker] at hm ⊢
        rw [hA, hm, map_zero]
    have hI : ∀ (A : M →ₗ[D] M), (∀ m, t (A m) = A (t m)) → I ≤ I.comap A := by
      rintro A hA _ ⟨m, rfl⟩
      exact ⟨A m, hA m⟩
    let XK := fun l : Fin d => (X l.castSucc).restrict (hK _ (htX l))
    let TK := fun l : Fin d => (T l.castSucc).restrict (hK _ (htT l))
    let TI := fun l : Fin d => (T l.castSucc).restrict (p := I) (q := I) fun m hm => hI _ (htT l) hm
    let XQ := fun l : Fin d => I.mapQ I (X l.castSucc) (hI _ (htX l))
    let TQ := fun l : Fin d => I.mapQ I (T l.castSucc) (hI _ (htT l))
    have hite : ∀ a b : Fin d, ∀ m : M, (if a.castSucc = b.castSucc then m else 0) =
        if a = b then m else 0 := fun a b m => by simp only [Fin.castSucc_inj]
    have hTTK : ∀ a b m, TK a (TK b m) = TK b (TK a m) :=
      fun a b m => Subtype.ext (hTT a.castSucc b.castSucc m.1)
    have hTXK : ∀ a b m, TK a (XK b m) = XK b (TK a m) + if a = b then m else 0 :=
      fun a b m => Subtype.ext <| (hTX a.castSucc b.castSucc m.1).trans <| by
        rw [hite, Submodule.coe_add, apply_ite Subtype.val, ZeroMemClass.coe_zero]
        rfl
    have hTTQ : ∀ a b m, TQ a (TQ b m) = TQ b (TQ a m) := fun a b m => by
      obtain ⟨m, rfl⟩ := I.mkQ_surjective m
      exact congrArg I.mkQ (hTT a.castSucc b.castSucc m)
    have hTXQ : ∀ a b m, TQ a (XQ b m) = XQ b (TQ a m) + if a = b then m else 0 := fun a b m => by
      obtain ⟨m, rfl⟩ := I.mkQ_surjective m
      refine (congrArg I.mkQ (hTX a.castSucc b.castSucc m)).trans ?_
      rw [hite, map_add, apply_ite I.mkQ, map_zero]
      rfl
    have hgK : Φ.HasFibreGrowth k g XK TK :=
      hM.of_injective hlast K.subtype K.injective_subtype (fun m => m.2) (fun _ _ => rfl)
        fun _ _ => rfl
    have hgQ : Φ.HasFibreGrowth k g XQ TQ :=
      hM.of_surjective hlast I.mkQ I.mkQ_surjective
        (fun m => (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self t m))
        (fun _ _ => rfl) fun _ _ => rfl
    refine CochainComplex.prop_koszulComplex_succ (DerivedCategory.homologyIn S) hc
      (fK := fun l => ModuleCat.ofHom (TK l))
      (fun a b => ModuleCat.hom_ext (LinearMap.ext fun m => hTTK b a m))
      (fI := fun l => ModuleCat.ofHom (TI l))
      (fun a b => ModuleCat.hom_ext (LinearMap.ext fun m =>
        Subtype.ext (hTT b.castSucc a.castSucc m.1)))
      (fQ := fun l => ModuleCat.ofHom (TQ l))
      (fun a b => ModuleCat.hom_ext (LinearMap.ext fun m => hTTQ b a m))
      (a := ModuleCat.ofHom K.subtype) (b := ModuleCat.ofHom t.rangeRestrict)
      (w := ModuleCat.hom_ext (LinearMap.ext fun m => Subtype.ext m.2)) ?_
      (c := ModuleCat.ofHom I.subtype) (d := ModuleCat.ofHom I.mkQ)
      (w' := ModuleCat.hom_ext (LinearMap.ext fun m => (Submodule.Quotient.mk_eq_zero _).2 m.2)) ?_
      (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)) (fun _ => rfl)
      (fun l => ModuleCat.hom_ext (LinearMap.ext fun m => Subtype.ext (htT l m)))
      (fun _ => rfl) (fun _ => rfl)
      (ih K XK TK hTTK hTXK hgK _) (ih (M ⧸ I) XQ TQ hTTQ hTXQ hgQ _)
    · refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective _).2 K.injective_subtype)
        ((ModuleCat.epi_iff_surjective _).2 t.surjective_rangeRestrict)
      rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
      exact fun m => ⟨fun h => ⟨⟨m, congrArg Subtype.val h⟩, rfl⟩,
        fun ⟨m', hm'⟩ => hm' ▸ Subtype.ext m'.2⟩
    · refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective _).2 I.injective_subtype)
        ((ModuleCat.epi_iff_surjective _).2 I.mkQ_surjective)
      rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
      exact fun m => ⟨fun h => ⟨⟨m, (Submodule.Quotient.mk_eq_zero _).1 h⟩, rfl⟩,
        fun ⟨m', hm'⟩ => hm' ▸ (Submodule.Quotient.mk_eq_zero _).2 m'.2⟩

end DifferentialFrame

end
