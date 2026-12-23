import Canon.Lemmas.Algebra.Homology.HomologyMultiples
import Canon.Lemmas.ClassicalLanglands.Koszul.RegularTermwise
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Koszul complexes of central scalars and their localisations

For central elements `aₗ` of a ring `R` every complex of `R`-modules has a Koszul complex, the
iterated cone of the multiplications. Let `ε : P ⟶ E` be a quasi-isomorphism, `μ : P ⟶ C` a map
killing the `aₗ` and `ν : L ⟶ E`. This gives a map from the homology of the Koszul complex of `L` to
that of `C`. Let the data map to similar data `Ex`, `Q`, `Cx` so that `L ⟶ Ex` is bijective up to a
commutative monoid `S` of scalars, the `aₗ` are regular on `Q`, and `Q ⧸ a Q ⟶ Cx` is surjective
with kernel fixed by a scalar `η` killing `Cx`. Then the composite to the homology of `Cx` is
surjective up to `S`, and up to `S` the scalar `η` fixes its kernel.

## Main results

* `CochainComplex.bijectiveUpTo_scalarConeMap`
* `CochainComplex.coneHomologyComparison_localisation`
-/

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe v u

namespace CochainComplex

variable {R : Type u} [Ring R]

/-- A map of modules is bijective up to multiples by a set of scalars. -/
def BijectiveUpTo (S : Submonoid R) {M N : ModuleCat.{v} R} (f : M ⟶ N) : Prop :=
  (∀ y, ∃ s ∈ S, ∃ x, f x = s • y) ∧ ∀ x, f x = 0 → ∃ s ∈ S, s • x = 0

variable {S : Submonoid R}

/-- Maps bijective up to commuting scalars induce such maps of mapping cones. -/
theorem bijectiveUpTo_mappingConeMap (hS : ∀ s ∈ S, ∀ t ∈ S, Commute s t)
    {K L K' L' : CochainComplex (ModuleCat.{v} R) ℤ} (φ : K ⟶ L) (φ' : K' ⟶ L') (a : K ⟶ K')
    (b : L ⟶ L') (comm : φ ≫ b = a ≫ φ') (ha : ∀ p, BijectiveUpTo S (a.f p))
    (hb : ∀ p, BijectiveUpTo S (b.f p)) (p : ℤ) :
    BijectiveUpTo S ((mappingCone.map φ φ' a b comm).f p) := by
  let F := (mappingCone.map φ φ' a b comm).f p
  let fst := (mappingCone.fst φ).1.v p (p + 1) rfl
  let snd := (mappingCone.snd φ).v p p (add_zero p)
  let fst' := (mappingCone.fst φ').1.v p (p + 1) rfl
  let snd' := (mappingCone.snd φ').v p p (add_zero p)
  let inl' := (mappingCone.inl φ').v (p + 1) p (by omega)
  let inr' := (mappingCone.inr φ').f p
  let inl := (mappingCone.inl φ).v (p + 1) p (by omega)
  let inr := (mappingCone.inr φ).f p
  have hl : inl ≫ F = a.f (p + 1) ≫ inl' := by
    simp [F, inl, inl', mappingCone.map]
  have hr : inr ≫ F = b.f p ≫ inr' := by
    simp [F, inr, inr', mappingCone.map]
  have hid : ∀ x, inl (fst x) + inr (snd x) = x := fun x =>
    congrArg (fun g : (mappingCone φ).X p ⟶ _ => g x) (mappingCone.id_X φ p (p + 1) rfl)
  have hid' : ∀ x, inl' (fst' x) + inr' (snd' x) = x := fun x =>
    congrArg (fun g : (mappingCone φ').X p ⟶ _ => g x) (mappingCone.id_X φ' p (p + 1) rfl)
  have hf' : ∀ x, fst' (F x) = a.f (p + 1) (fst x) := fun x => by
    conv_lhs => rw [← hid x, map_add, map_add]
    have h₁ : inl ≫ F ≫ fst' = a.f (p + 1) := by simp [reassoc_of% hl, inl', fst']
    have h₂ : inr ≫ F ≫ fst' = 0 := by simp [reassoc_of% hr, inr', fst']
    exact (congrArg₂ (· + ·) (congrArg (fun g : K.X (p + 1) ⟶ _ => g (fst x)) h₁)
      (congrArg (fun g : L.X p ⟶ _ => g (snd x)) h₂)).trans (add_zero _)
  have hs' : ∀ x, snd' (F x) = b.f p (snd x) := fun x => by
    conv_lhs => rw [← hid x, map_add, map_add]
    have h₁ : inl ≫ F ≫ snd' = 0 := by simp [reassoc_of% hl, inl', snd']
    have h₂ : inr ≫ F ≫ snd' = b.f p := by simp [reassoc_of% hr, inr', snd']
    exact (congrArg₂ (· + ·) (congrArg (fun g : K.X (p + 1) ⟶ _ => g (fst x)) h₁)
      (congrArg (fun g : L.X p ⟶ _ => g (snd x)) h₂)).trans (zero_add _)
  refine ⟨fun y => ?_, fun x hx => ?_⟩
  · obtain ⟨s, hs, x₁, h₁⟩ := (ha (p + 1)).1 (fst' y)
    obtain ⟨t, ht, x₂, h₂⟩ := (hb p).1 (snd' y)
    refine ⟨t * s, S.mul_mem ht hs, inl (t • x₁) + inr (s • x₂), ?_⟩
    have e₁ : F (inl x₁) = inl' (s • fst' y) :=
      (congrArg (fun g : K.X (p + 1) ⟶ _ => g x₁) hl).trans (congrArg inl' h₁)
    have e₂ : F (inr x₂) = inr' (t • snd' y) :=
      (congrArg (fun g : L.X p ⟶ _ => g x₂) hr).trans (congrArg inr' h₂)
    change F _ = _
    conv_rhs => rw [← hid' y]
    rw [map_add, map_smul, map_smul, map_smul, map_smul, e₁, e₂, map_smul, map_smul, smul_smul,
      smul_smul, (hS s hs t ht).eq, smul_add]
  · obtain ⟨s, hs, h₁⟩ := (ha (p + 1)).2 (fst x)
      ((hf' x).symm.trans ((congrArg fst' hx).trans (map_zero _)))
    obtain ⟨t, ht, h₂⟩ := (hb p).2 (snd x)
      ((hs' x).symm.trans ((congrArg snd' hx).trans (map_zero _)))
    refine ⟨t * s, S.mul_mem ht hs, ?_⟩
    refine (congrArg ((t * s) • ·) (hid x)).symm.trans ?_
    have e₁ : (t * s) • fst x = 0 := by rw [mul_smul, h₁, smul_zero]
    have e₂ : (t * s) • snd x = 0 := by rw [(hS t ht s hs).eq, mul_smul, h₂, smul_zero]
    change (t * s) • (inl (fst x) + inr (snd x)) = 0
    rw [smul_add, ← map_smul inl.hom, ← map_smul inr.hom, e₁, e₂, map_zero, map_zero, add_zero]

/-- Maps out of iterated cones are compatible with composition. -/
theorem iteratedConeAug_comp {C : Type*} [Category C] [Abelian C] : ∀ (n : ℕ)
    {L M M' : CochainComplex C ℤ} (f : Fin n → (L ⟶ L)) (h : ∀ i j, f i ≫ f j = f j ≫ f i)
    (a : L ⟶ M) (ha : ∀ i, f i ≫ a = 0) (t : M ⟶ M'),
    iteratedConeAug n f h a ha ≫ t =
      iteratedConeAug n f h (a ≫ t) (fun i => by rw [reassoc_of% ha i, zero_comp])
  | 0, _, _, _, _, _, _, _, _ => rfl
  | n + 1, _, _, _, f, _, a, ha, t => by
    refine (iteratedConeAug_comp n _ _ _ _ t).trans ?_
    exact iteratedConeAug_congr n _ _ (descShortComplex_comp (ShortComplex.mk (f 0) a (ha 0)) t)

variable {n : ℕ} (a : Fin n → Subring.center R)

/-- Multiplication by a central element on a complex. -/
def scalarEnd (r : Subring.center R) (K : CochainComplex (ModuleCat.{v} R) ℤ) : K ⟶ K where
  f p := ModuleCat.ofHom
    { toFun := fun x : K.X p => (r : R) • x
      map_add' := smul_add _
      map_smul' := fun s x => by
        rw [RingHom.id_apply, smul_smul, smul_smul, (Subring.mem_center_iff.1 r.2 s).symm] }
  comm' i j _ := ModuleCat.hom_ext (LinearMap.ext fun x => map_smul (K.d i j).hom (r : R) x)

theorem scalarEnd_f_apply (r : Subring.center R) (K : CochainComplex (ModuleCat.{v} R) ℤ) (p : ℤ)
    (x : K.X p) : (scalarEnd r K).f p x = (r : R) • x :=
  rfl

theorem scalarEnd_naturality (r : Subring.center R) {K L : CochainComplex (ModuleCat.{v} R) ℤ}
    (φ : K ⟶ L) : scalarEnd r K ≫ φ = φ ≫ scalarEnd r L := by
  ext p x
  exact map_smul (φ.f p).hom (r : R) x

theorem scalarEnd_comm (r r' : Subring.center R) (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    scalarEnd r K ≫ scalarEnd r' K = scalarEnd r' K ≫ scalarEnd r K :=
  scalarEnd_naturality r (scalarEnd r' K)

/-- The Koszul complex of central elements on a complex. -/
abbrev scalarCone (K : CochainComplex (ModuleCat.{v} R) ℤ) : CochainComplex (ModuleCat.{v} R) ℤ :=
  iteratedCone n K (fun l => scalarEnd (a l) K) fun i j => scalarEnd_comm (a i) (a j) K

/-- The map of Koszul complexes induced by a map of complexes. -/
abbrev scalarConeMap {K L : CochainComplex (ModuleCat.{v} R) ℤ} (φ : K ⟶ L) :
    scalarCone a K ⟶ scalarCone a L :=
  iteratedConeMap n _ _ _ _ φ fun l => scalarEnd_naturality (a l) φ

theorem scalarConeMap_comp {K L M : CochainComplex (ModuleCat.{v} R) ℤ} (φ : K ⟶ L) (ψ : L ⟶ M) :
    scalarConeMap a (φ ≫ ψ) = scalarConeMap a φ ≫ scalarConeMap a ψ :=
  iteratedConeMap_comp n _ _ _ _ _ _ φ ψ _ _

/-- The iterated cones of maps bijective up to commuting scalars are bijective up to them. -/
theorem bijectiveUpTo_iteratedConeMap (hS : ∀ s ∈ S, ∀ t ∈ S, Commute s t) : ∀ (n : ℕ)
    {K L : CochainComplex (ModuleCat.{v} R) ℤ} (f : Fin n → (K ⟶ K)) (g : Fin n → (L ⟶ L))
    (h : ∀ i j, f i ≫ f j = f j ≫ f i) (h' : ∀ i j, g i ≫ g j = g j ≫ g i) (φ : K ⟶ L)
    (hφ : ∀ i, f i ≫ φ = φ ≫ g i), (∀ p, BijectiveUpTo S (φ.f p)) →
      ∀ p, BijectiveUpTo S ((iteratedConeMap n f g h h' φ hφ).f p)
  | 0, _, _, _, _, _, _, _, _, hb => hb
  | n + 1, _, _, f, g, _, _, φ, hφ, hb =>
    bijectiveUpTo_iteratedConeMap hS n _ _ _ _ _ _
      (bijectiveUpTo_mappingConeMap hS (f 0) (g 0) φ φ (hφ 0) hb hb)

/-- Bijectivity up to commuting scalars passes to Koszul complexes. -/
theorem bijectiveUpTo_scalarConeMap (hS : ∀ s ∈ S, ∀ t ∈ S, Commute s t)
    {K L : CochainComplex (ModuleCat.{v} R) ℤ} (φ : K ⟶ L) (hφ : ∀ p, BijectiveUpTo S (φ.f p))
    (p : ℤ) : BijectiveUpTo S ((scalarConeMap a φ).f p) :=
  bijectiveUpTo_iteratedConeMap hS n _ _ _ _ φ _ hφ p

/-- A quasi-isomorphism induces an isomorphism on the homology of Koszul complexes. -/
theorem isIso_homologyMap_scalarConeMap {K L : CochainComplex (ModuleCat.{v} R) ℤ} (φ : K ⟶ L)
    [QuasiIso φ] (i : ℤ) : IsIso (homologyMap (scalarConeMap a φ) i) := by
  have := quasiIso_iteratedConeMap n _ _ (fun i j => scalarEnd_comm (a i) (a j) K)
    (fun i j => scalarEnd_comm (a i) (a j) L) φ (fun l => scalarEnd_naturality (a l) φ) ‹_›
  infer_instance

/-- The map from the homology of the Koszul complex of `L` to that of `C` given by `ν : L ⟶ E`, a
quasi-isomorphism `P ⟶ E` and a map `P ⟶ C` killing the scalars. -/
def coneHomologyComparison {L E P C : CochainComplex (ModuleCat.{v} R) ℤ} (ν : L ⟶ E) (ε : P ⟶ E)
    [QuasiIso ε] (μ : P ⟶ C) (hμ : ∀ l, scalarEnd (a l) P ≫ μ = 0) (i : ℤ) :
    (scalarCone a L).homology i ⟶ C.homology i :=
  haveI := isIso_homologyMap_scalarConeMap a ε i
  homologyMap (scalarConeMap a ν) i ≫ inv (homologyMap (scalarConeMap a ε) i) ≫
    homologyMap (iteratedConeAug n (fun l => scalarEnd (a l) P) _ μ hμ) i

variable {L E P C E' P' C' : CochainComplex (ModuleCat.{v} R) ℤ} (ν : L ⟶ E) (ε : P ⟶ E)
  [QuasiIso ε] (μ : P ⟶ C) (hμ : ∀ l, scalarEnd (a l) P ≫ μ = 0) (g : E ⟶ E') (ε' : P' ⟶ E')
  [QuasiIso ε'] (μ' : P' ⟶ C') (hμ' : ∀ l, scalarEnd (a l) P' ≫ μ' = 0) (gP : P ⟶ P') (γ : C ⟶ C')
  (hε : gP ≫ ε' = ε ≫ g) (hγ : μ ≫ γ = gP ≫ μ')

include hε hγ in
/-- The comparison is natural. -/
theorem coneHomologyComparison_comp_homologyMap (i : ℤ) :
    coneHomologyComparison a ν ε μ hμ i ≫ homologyMap γ i = coneHomologyComparison a (ν ≫ g) ε' μ' hμ' i := by
  have := isIso_homologyMap_scalarConeMap a ε i
  have := isIso_homologyMap_scalarConeMap a ε' i
  have h₁ : iteratedConeAug n (fun l => scalarEnd (a l) P) (fun _ _ => scalarEnd_comm _ _ _) μ hμ ≫
      γ = scalarConeMap a gP ≫
        iteratedConeAug n (fun l => scalarEnd (a l) P') (fun _ _ => scalarEnd_comm _ _ _) μ' hμ' := by
    rw [iteratedConeAug_comp, iteratedConeMap_aug]
    exact iteratedConeAug_congr n _ _ hγ
  have h₂ : inv (homologyMap (scalarConeMap a ε) i) ≫ homologyMap (scalarConeMap a gP) i =
      homologyMap (scalarConeMap a g) i ≫ inv (homologyMap (scalarConeMap a ε') i) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, ← homologyMap_comp,
      ← homologyMap_comp, ← scalarConeMap_comp, ← scalarConeMap_comp]
    simp only [hε]
  simp only [coneHomologyComparison, Category.assoc, ← homologyMap_comp, h₁, scalarConeMap_comp]
  rw [homologyMap_comp, reassoc_of% h₂, homologyMap_comp, Category.assoc]

variable (hS : ∀ s ∈ S, ∀ t ∈ S, Commute s t) (η : R)
  (hν : ∀ p, BijectiveUpTo S ((ν ≫ g).f p))
  (hreg : ∀ p (j : Fin n) (m : P'.X p),
    (a j : R) • m ∈ ⨆ l : {l // l < j}, LinearMap.range ((scalarEnd (a l.1) P').f p).hom →
      m ∈ ⨆ l : {l // l < j}, LinearMap.range ((scalarEnd (a l.1) P').f p).hom)
  (hsurj : ∀ p, Function.Surjective (μ'.f p))
  (hker : ∀ p (m : P'.X p), μ'.f p m = 0 →
    η • m - m ∈ ⨆ l, LinearMap.range ((scalarEnd (a l) P').f p).hom)
  (hη : ∀ p (y : C'.X p), η • y = 0)

include hμ' hreg hsurj hker hη in
/-- After the regular part the comparison is surjective and the scalar fixes its kernel. -/
theorem homologyMap_aug_idempotent (i : ℤ) :
    Function.Surjective (homologyMap (iteratedConeAug n (fun l => scalarEnd (a l) P')
        (fun _ _ => scalarEnd_comm _ _ _) μ' hμ') i) ∧
      ∀ z, homologyMap (iteratedConeAug n (fun l => scalarEnd (a l) P')
        (fun _ _ => scalarEnd_comm _ _ _) μ' hμ') i z = 0 → η • z = z := by
  let J : ∀ p, Submodule R (P'.X p) := fun p =>
    ⨆ l, LinearMap.range ((scalarEnd (a l) P').f p).hom
  have hJ : ∀ p q, J p ≤ (J q).comap (P'.d p q).hom := fun p q => by
    refine iSup_le fun l => ?_
    rintro _ ⟨x, rfl⟩
    exact Submodule.mem_iSup_of_mem l ⟨P'.d p q x, (map_smul (P'.d p q).hom _ x).symm⟩
  let K : CochainComplex (ModuleCat.{v} R) ℤ :=
    { X := fun p => ModuleCat.of R (P'.X p ⧸ J p)
      d := fun p q => ModuleCat.ofHom (Submodule.mapQ _ _ (P'.d p q).hom (hJ p q))
      shape := fun p q hpq => ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x =>
        congrArg Submodule.Quotient.mk
          (congrArg (fun φ : P'.X p ⟶ P'.X q => φ.hom x) (P'.shape p q hpq))))
      d_comp_d' := fun p q r _ _ => ModuleCat.hom_ext (Submodule.linearMap_qext _
        (LinearMap.ext fun x => congrArg Submodule.Quotient.mk
          (congrArg (fun φ : P'.X p ⟶ P'.X r => φ.hom x) (P'.d_comp_d p q r)))) }
  let q : P' ⟶ K :=
    { f := fun p => ModuleCat.ofHom (J p).mkQ
      comm' := fun _ _ _ => rfl }
  have hJμ : ∀ p, J p ≤ LinearMap.ker (μ'.f p).hom := fun p => by
    refine iSup_le fun l => ?_
    rintro _ ⟨x, rfl⟩
    exact congrArg (fun φ : P' ⟶ C' => (φ.f p) x) (hμ' l)
  let b : K ⟶ C' :=
    { f := fun p => ModuleCat.ofHom ((J p).liftQ (μ'.f p).hom (hJμ p))
      comm' := fun p r _ => ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x =>
        congrArg (fun φ : P'.X p ⟶ C'.X r => φ.hom x) (μ'.comm p r))) }
  have hq : ∀ l, scalarEnd (a l) P' ≫ q = 0 := fun l => by
    ext p x
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_iSup_of_mem l ⟨x, rfl⟩)
  have hqb : q ≫ b = μ' := by ext p x; rfl
  have := quasiIso_iteratedConeAug_of_regular_termwise n (fun l => scalarEnd (a l) P')
    (fun _ _ => scalarEnd_comm _ _ _) q hq fun p =>
      ⟨Submodule.mkQ_surjective _, Submodule.ker_mkQ _, hreg p⟩
  obtain ⟨hsur, hfix⟩ := homologyMap_idempotent b η (fun p x hx => by
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact (Submodule.Quotient.eq _).2 (hker p m hx))
    hη (fun p y => by
      obtain ⟨m, hm⟩ := hsurj p y
      exact ⟨Submodule.Quotient.mk m, hm⟩) i
  have e : iteratedConeAug n (fun l => scalarEnd (a l) P') (fun _ _ => scalarEnd_comm _ _ _) μ' hμ' =
      iteratedConeAug n (fun l => scalarEnd (a l) P') (fun _ _ => scalarEnd_comm _ _ _) q hq ≫ b :=
    (iteratedConeAug_congr n _ _ hqb.symm).trans (iteratedConeAug_comp n _ _ q hq b).symm
  rw [e, homologyMap_comp]
  have hiso : IsIso (homologyMap (iteratedConeAug n (fun l => scalarEnd (a l) P')
      (fun _ _ => scalarEnd_comm _ _ _) q hq) i) := inferInstance
  obtain ⟨hinj, hs⟩ := (ConcreteCategory.isIso_iff_bijective _).1 hiso
  refine ⟨hsur.comp hs, fun z hz => hinj ?_⟩
  rw [map_smul]
  exact hfix _ hz

include hε hγ hS hν hreg hsurj hker hη hμ' in
/-- **The localised comparison.** -/
theorem coneHomologyComparison_localisation (i : ℤ) :
    (∀ y, ∃ s ∈ S, ∃ v, homologyMap γ i (coneHomologyComparison a ν ε μ hμ i v) = s • y) ∧
      ∀ v, homologyMap γ i (coneHomologyComparison a ν ε μ hμ i v) = 0 →
        ∃ s ∈ S, s • η • v = s • v := by
  have := isIso_homologyMap_scalarConeMap a ε' i
  obtain ⟨hφs, hφk⟩ := homologyMap_multiples (scalarConeMap a (ν ≫ g)) S
    (fun p => (bijectiveUpTo_scalarConeMap a hS _ hν p).1)
    (fun p => (bijectiveUpTo_scalarConeMap a hS _ hν p).2) i
  obtain ⟨hψs, hψk⟩ := homologyMap_aug_idempotent a μ' hμ' η hreg hsurj hker hη i
  let ψ := inv (homologyMap (scalarConeMap a ε') i) ≫
    homologyMap (iteratedConeAug n (fun l => scalarEnd (a l) P')
      (fun _ _ => scalarEnd_comm _ _ _) μ' hμ') i
  obtain ⟨hinj, hs⟩ := (ConcreteCategory.isIso_iff_bijective
    (inv (homologyMap (scalarConeMap a ε') i))).1 inferInstance
  have hψ : ∀ v, homologyMap γ i (coneHomologyComparison a ν ε μ hμ i v) =
      ψ (homologyMap (scalarConeMap a (ν ≫ g)) i v) := fun v =>
    congrArg (fun f : (scalarCone a L).homology i ⟶ C'.homology i => f v)
      (coneHomologyComparison_comp_homologyMap a ν ε μ hμ g ε' μ' hμ' gP γ hε hγ i)
  refine ⟨fun y => ?_, fun v hv => ?_⟩
  · obtain ⟨z, hz⟩ := (hψs.comp hs) y
    obtain ⟨s, hs', v, hv⟩ := hφs z
    exact ⟨s, hs', v, by rw [hψ, hv, map_smul]; exact congrArg (s • ·) hz⟩
  · rw [hψ] at hv
    have hfix : η • homologyMap (scalarConeMap a (ν ≫ g)) i v =
        homologyMap (scalarConeMap a (ν ≫ g)) i v :=
      hinj ((map_smul _ η _).trans (hψk _ hv))
    obtain ⟨s, hs', h⟩ := hφk (η • v - v) (by rw [map_sub, map_smul, hfix, sub_self])
    exact ⟨s, hs', sub_eq_zero.1 (by rw [← smul_sub]; exact h)⟩

end CochainComplex
