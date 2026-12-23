import Canon.AlgebraicGeometry.Sites.Syntomic
import Canon.Lemmas.ComplementaryLemmas.SynEtDifferentials.Glue
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Differentials on affine charts

The maps between the differentials of affine charts are compatible, and passing to a basic open is
a localisation.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false

namespace ComplementaryLemmas.SynEtDifferentials

variable {A₁ A₂ A₃ B₁ B₂ B₃ : CommRingCat.{u}} {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} {f₃ : A₃ ⟶ B₃}

/-- The differentials are spanned by the `db`. -/
theorem span_range_d (f₁ : A₁ ⟶ B₁) : Submodule.span B₁ (Set.range fun b : B₁ ↦
    (CommRingCat.KaehlerDifferential.d b : CommRingCat.KaehlerDifferential f₁)) = ⊤ :=
  let := f₁.hom.toAlgebra
  KaehlerDifferential.span_range_derivation A₁ B₁

/-- The map of differentials of a commutative square of rings, as a semilinear map. -/
def kaehlerMap {g : A₁ ⟶ A₂} {g' : B₁ ⟶ B₂} (fac : g ≫ f₂ = f₁ ≫ g') :
    CommRingCat.KaehlerDifferential f₁ →ₛₗ[g'.hom] CommRingCat.KaehlerDifferential f₂ where
  toFun := (CommRingCat.KaehlerDifferential.map fac).hom
  map_add' := (CommRingCat.KaehlerDifferential.map fac).hom.map_add
  map_smul' := (CommRingCat.KaehlerDifferential.map fac).hom.map_smul

/-- The map of differentials sends `db` to `d` of the image of `b`. -/
theorem kaehlerMap_d {g : A₁ ⟶ A₂} {g' : B₁ ⟶ B₂} (fac : g ≫ f₂ = f₁ ≫ g') (b : B₁) :
    kaehlerMap fac (CommRingCat.KaehlerDifferential.d b) =
      CommRingCat.KaehlerDifferential.d (g' b) :=
  CommRingCat.KaehlerDifferential.map_d fac b

/-- Semilinear maps on differentials that agree on the `db` are equal. -/
theorem semilinearMap_ext {M : Type*} [AddCommGroup M] [Module B₂ M] {r : B₁ →+* B₂}
    {φ ψ : CommRingCat.KaehlerDifferential f₁ →ₛₗ[r] M}
    (h : ∀ b : B₁, φ (CommRingCat.KaehlerDifferential.d b) =
      ψ (CommRingCat.KaehlerDifferential.d b)) :
    φ = ψ :=
  LinearMap.ext_on_range (span_range_d f₁) h

/-- The maps of differentials compose. -/
theorem kaehlerMap_kaehlerMap {g : A₁ ⟶ A₂} {g' : B₁ ⟶ B₂} (fac : g ≫ f₂ = f₁ ≫ g')
    {h : A₂ ⟶ A₃} {h' : B₂ ⟶ B₃} (fac' : h ≫ f₃ = f₂ ≫ h') {k : A₁ ⟶ A₃} {k' : B₁ ⟶ B₃}
    (fac'' : k ≫ f₃ = f₁ ≫ k') (hk : g' ≫ h' = k') (x : CommRingCat.KaehlerDifferential f₁) :
    kaehlerMap fac' (kaehlerMap fac x) = kaehlerMap fac'' x := by
  subst hk
  have : RingHomCompTriple g'.hom h'.hom (g' ≫ h').hom := ⟨rfl⟩
  refine DFunLike.congr_fun (f := (kaehlerMap fac').comp (kaehlerMap fac))
    (semilinearMap_ext fun b ↦ ?_) x
  rw [LinearMap.comp_apply, kaehlerMap_d, kaehlerMap_d, kaehlerMap_d]
  rfl

section Localization

variable {A B C : CommRingCat.{u}} {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C}
  (fac : 𝟙 A ≫ h = f ≫ g) (b : B)
  (hb : letI := g.hom.toAlgebra; IsLocalization.Away b C)

/-- Over a fixed base, the map of differentials is the usual one. -/
theorem kaehlerMap_eq_map :
    letI := f.hom.toAlgebra; letI := g.hom.toAlgebra; letI := h.hom.toAlgebra
    letI : IsScalarTower A B C := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom fac)
    ∀ x : Ω[B⁄A], KaehlerDifferential.map A A B C x = kaehlerMap fac x := by
  algebraize [f.hom, g.hom, h.hom]
  have : IsScalarTower A B C := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom fac)
  intro x
  have hx : x ∈ Submodule.span B (Set.range (KaehlerDifferential.D A B)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact (map_zero (kaehlerMap fac)).symm
  | mem _ h =>
    obtain ⟨b, rfl⟩ := h
    rw [KaehlerDifferential.map_D]
    exact (kaehlerMap_d fac b).symm
  | add x y _ _ hx hy => rw [map_add, hx, hy]; exact (map_add (kaehlerMap fac) x y).symm
  | smul c x _ hx =>
    rw [map_smul, hx]
    exact (map_smulₛₗ (kaehlerMap fac) c x).symm

include hb in
/-- A differential that vanishes on a basic open is killed by a power of its function. -/
theorem exists_pow_smul_eq_zero (x : CommRingCat.KaehlerDifferential f)
    (hx : kaehlerMap fac x = 0) : ∃ n : ℕ, b ^ n • x = 0 := by
  algebraize [f.hom, g.hom, h.hom]
  have : IsScalarTower A B C := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom fac)
  have : IsLocalization.Away b C := hb
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers b)
    (KaehlerDifferential.map A A B C) (m := x)).1 ((kaehlerMap_eq_map fac x).trans hx)
  exact ⟨n, hn⟩

include hb in
/-- A differential on a basic open extends after multiplication by a power of its function. -/
theorem exists_kaehlerMap_eq_pow_smul (y : CommRingCat.KaehlerDifferential h) :
    ∃ (n : ℕ) (x : CommRingCat.KaehlerDifferential f), kaehlerMap fac x = g b ^ n • y := by
  algebraize [f.hom, g.hom, h.hom]
  have : IsScalarTower A B C := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom fac)
  have : IsLocalization.Away b C := hb
  obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hn⟩ := IsLocalizedModule.surj (Submonoid.powers b)
    (KaehlerDifferential.map A A B C) y
  refine ⟨n, x, (kaehlerMap_eq_map fac x).symm.trans (hn.symm.trans ?_)⟩
  refine (algebraMap_smul (M := Ω[C⁄A]) C (b ^ n) y).symm.trans ?_
  rw [map_pow]
  rfl

end Localization

/-- The map of differentials depends only on the map of the upper rings. -/
theorem kaehlerMap_congr {g₁ g₂ : A₁ ⟶ A₂} {g' : B₁ ⟶ B₂} (fac₁ : g₁ ≫ f₂ = f₁ ≫ g')
    (fac₂ : g₂ ≫ f₂ = f₁ ≫ g') : kaehlerMap fac₁ = kaehlerMap fac₂ :=
  semilinearMap_ext fun b ↦ (kaehlerMap_d fac₁ b).trans (kaehlerMap_d fac₂ b).symm

/-- Equal maps of the upper rings give equal maps of differentials. -/
theorem kaehlerMap_congr_of_eq {g₁ g₂ : A₁ ⟶ A₂} {g₁' g₂' : B₁ ⟶ B₂} (fac₁ : g₁ ≫ f₂ = f₁ ≫ g₁')
    (fac₂ : g₂ ≫ f₂ = f₁ ≫ g₂') (h : g₁' = g₂') (x : CommRingCat.KaehlerDifferential f₁) :
    kaehlerMap fac₁ x = kaehlerMap fac₂ x := by
  subst h
  rw [kaehlerMap_congr fac₁ fac₂]

section Charts

variable {U X : Scheme.{u}} {f : U ⟶ X}

/-- The chart with the same base and a smaller affine open above. -/
abbrev shrink (c : f.KaehlerChart) (V : U.affineOpens) (h : V.1 ≤ c.1.1.1) : f.KaehlerChart :=
  ⟨(V, c.1.2), h.trans c.2⟩

/-- Restriction of differentials to a smaller affine open above. -/
abbrev res (c : f.KaehlerChart) (V : U.affineOpens) (h : V.1 ≤ c.1.1.1) :
    f.kaehlerAt c →ₛₗ[(U.presheaf.map (homOfLE h).op).hom] f.kaehlerAt (shrink c V h) :=
  f.kaehlerRestrict c (shrink c V h) h le_rfl

/-- A function that defines a basic open of a chart. -/
abbrev basic (c : f.KaehlerChart) (b : Γ(U, c.1.1.1)) : U.affineOpens :=
  ⟨U.basicOpen b, c.1.1.2.basicOpen b⟩

theorem res_basic_eq (c : f.KaehlerChart) (b : Γ(U, c.1.1.1)) (x : f.kaehlerAt c) :
    res c (basic c b) (U.basicOpen_le b) x = kaehlerMap (g := 𝟙 _)
      (g' := U.presheaf.map (homOfLE (U.basicOpen_le b)).op) (f₂ := f.appLE c.1.2.1 (U.basicOpen b)
        ((U.basicOpen_le b).trans c.2)) (by rw [Category.id_comp, Scheme.Hom.appLE_map]) x :=
  DFunLike.congr_fun (kaehlerMap_congr _ _) x

/-- Restrictions compose. -/
theorem restrict_restrict (c₁ c₂ c₃ : f.KaehlerChart) (hV : c₂.1.1.1 ≤ c₁.1.1.1)
    (hW : c₂.1.2.1 ≤ c₁.1.2.1) (hV' : c₃.1.1.1 ≤ c₂.1.1.1) (hW' : c₃.1.2.1 ≤ c₂.1.2.1)
    (x : f.kaehlerAt c₁) : f.kaehlerRestrict c₂ c₃ hV' hW' (f.kaehlerRestrict c₁ c₂ hV hW x) =
      f.kaehlerRestrict c₁ c₃ (hV'.trans hV) (hW'.trans hW) x :=
  kaehlerMap_kaehlerMap _ _ _ (by rw [← Functor.map_comp, ← op_comp, homOfLE_comp]) x

/-- Restrictions to smaller affine opens above compose. -/
theorem res_res (c : f.KaehlerChart) (V : U.affineOpens) (hV : V.1 ≤ c.1.1.1) (W : U.affineOpens)
    (hW : W.1 ≤ V.1) (x : f.kaehlerAt c) :
    res (shrink c V hV) W hW (res c V hV x) = res c W (hW.trans hV) x :=
  restrict_restrict _ _ _ _ _ _ _ x

/-- A differential on a chart that vanishes on a basic open is killed by a power of its function. -/
theorem exists_pow_smul_eq_zero_of_res (c : f.KaehlerChart) (b : Γ(U, c.1.1.1)) (x : f.kaehlerAt c)
    (hx : res c (basic c b) (U.basicOpen_le b) x = 0) : ∃ n : ℕ, b ^ n • x = 0 :=
  exists_pow_smul_eq_zero _ b (c.1.1.2.isLocalization_basicOpen b) x
    ((res_basic_eq c b x).symm.trans hx)

/-- **Differentials on a chart are determined locally.** -/
theorem eq_of_locally (c : f.KaehlerChart) (x y : f.kaehlerAt c)
    (h : ∀ u ∈ c.1.1.1, ∃ (V : U.affineOpens) (hV : V.1 ≤ c.1.1.1), u ∈ V.1 ∧
      res c V hV x = res c V hV y) : x = y := by
  have key (u : c.1.1.1) : ∃ b : Γ(U, c.1.1.1), u.1 ∈ U.basicOpen b ∧ b • (x - y) = 0 := by
    obtain ⟨V, hV, hu, hxy⟩ := h u u.2
    obtain ⟨b, hb, hub⟩ := c.1.1.2.exists_basicOpen_le (V := V.1) ⟨u, hu⟩ u.2
    obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero_of_res c b (x - y) (by
      rw [map_sub, ← res_res c V hV (basic c b) hb, ← res_res c V hV (basic c b) hb, hxy, sub_self])
    refine ⟨b ^ (n + 1), ?_, by rw [pow_succ', mul_smul, hn, smul_zero]⟩
    rw [U.basicOpen_pow _ n.succ_pos]
    exact hub
  choose b hb hbx using key
  have hspan : Ideal.span (Set.range b) = ⊤ := by
    rw [← c.1.1.2.self_le_iSup_basicOpen_iff]
    intro u hu
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨b ⟨u, hu⟩, ⟨u, hu⟩, rfl⟩, hb ⟨u, hu⟩⟩
  have : (1 : Γ(U, c.1.1.1)) • (x - y) = 0 := by
    have h1 : (1 : Γ(U, c.1.1.1)) ∈ Ideal.span (Set.range b) := hspan ▸ trivial
    refine (Ideal.span_le.2 (Set.range_subset_iff.2 fun u ↦ ?_) : Ideal.span (Set.range b) ≤
      LinearMap.ker (LinearMap.toSpanSingleton Γ(U, c.1.1.1) _ (x - y))) h1
    exact hbx u
  rwa [one_smul, sub_eq_zero] at this

/-- **Differentials on a chart can be glued** from basic opens. -/
theorem exists_glue_res (c : f.KaehlerChart) {ι : Type*} [Finite ι] (b : ι → Γ(U, c.1.1.1))
    (hb : Ideal.span (Set.range b) = ⊤)
    (y : ∀ i, f.kaehlerAt (shrink c (basic c (b i)) (U.basicOpen_le (b i))))
    (hy : ∀ i j, res (shrink c (basic c (b i)) (U.basicOpen_le (b i))) (basic c (b i * b j))
        ((U.basicOpen_mul _ _).trans_le inf_le_left) (y i) =
      res (shrink c (basic c (b j)) (U.basicOpen_le (b j))) (basic c (b i * b j))
        ((U.basicOpen_mul _ _).trans_le inf_le_right) (y j)) :
    ∃ x, ∀ i, res c (basic c (b i)) (U.basicOpen_le (b i)) x = y i := by
  refine exists_glue b hb (fun i ↦ res c (basic c (b i)) (U.basicOpen_le (b i))) (fun i ↦ ?_)
    (fun i z ↦ ?_) y fun i j n x₁ x₂ h₁ h₂ ↦ ?_
  · have := c.1.1.2.isLocalization_basicOpen (b i)
    exact IsLocalization.Away.algebraMap_isUnit (S := Γ(U, U.basicOpen (b i))) (b i)
  · obtain ⟨n, x, hx⟩ := exists_kaehlerMap_eq_pow_smul (g := U.presheaf.map
      (homOfLE (U.basicOpen_le (b i))).op) (f := f.appLE c.1.2.1 c.1.1.1 c.2)
      (by rw [Category.id_comp, Scheme.Hom.appLE_map]) (b i)
      (c.1.1.2.isLocalization_basicOpen (b i)) z
    exact ⟨n, x, (res_basic_eq c (b i) x).trans hx⟩
  · refine exists_pow_smul_eq_zero_of_res c (b i * b j) _ ?_
    rw [map_sub, map_smulₛₗ, map_smulₛₗ, ← res_res c (basic c (b i)) (U.basicOpen_le (b i))
      (basic c (b i * b j)) ((U.basicOpen_mul _ _).trans_le inf_le_left) x₁, h₁,
      ← res_res c (basic c (b j)) (U.basicOpen_le (b j))
      (basic c (b i * b j)) ((U.basicOpen_mul _ _).trans_le inf_le_right) x₂, h₂, map_smulₛₗ,
      map_smulₛₗ, hy]
    have h (V : U.affineOpens) (hV : V.1 ≤ c.1.1.1) (W : U.affineOpens) (hW : W.1 ≤ V.1)
        (a : Γ(U, c.1.1.1)) : (U.presheaf.map (homOfLE hW).op).hom
          ((U.presheaf.map (homOfLE hV).op).hom a ^ n) =
            (U.presheaf.map (homOfLE (hW.trans hV)).op).hom (a ^ n) := by
      rw [map_pow, map_pow, ← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
    have e₁ := h (basic c (b i)) (U.basicOpen_le (b i)) (basic c (b i * b j))
      ((U.basicOpen_mul _ _).trans_le inf_le_left) (b i)
    have e₂ := h (basic c (b j)) (U.basicOpen_le (b j)) (basic c (b i * b j))
      ((U.basicOpen_mul _ _).trans_le inf_le_right) (b j)
    have key {S N : Type u} [CommRing S] [AddCommGroup N] [Module S N] {s t s' t' : S} (hs : s' = s)
        (ht : t' = t) (z : N) : t • s' • z - s • t' • z = 0 := by
      rw [hs, ht, smul_smul, smul_smul, mul_comm, sub_self]
    exact key e₁ e₂ _

end Charts

end ComplementaryLemmas.SynEtDifferentials
