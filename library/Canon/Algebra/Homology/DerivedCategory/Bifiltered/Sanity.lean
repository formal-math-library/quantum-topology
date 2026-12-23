import Canon.Algebra.Homology.DerivedCategory.Bifiltered

universe v u

open CategoryTheory Limits Opposite CochainComplex HomComplex

/-- `ℤ̄ = ℤ ∪ {-∞, +∞}`. -/
local notation "ℤ∞" => WithBot (WithTop ℤ)

/-- An integer as an element of `ℤ̄`. -/
local notation "⌜" n "⌝" => (((n : ℤ) : WithTop ℤ) : WithBot (WithTop ℤ))

namespace CochainComplex.BifilteredSanity

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- `τ_{>ℓ} K` is acyclic in every degree `q ≤ ℓ` (so it kills `H^ℓ`, unlike `τ_{≥ℓ}`).
Catalogue: rt-def-truncation-functor. -/
theorem truncGT_exactAt (K : CochainComplex C ℤ) (ℓ q : ℤ) (hq : q ≤ ℓ) :
    (K.truncGT ℓ).ExactAt q := by
  obtain ⟨k, rfl⟩ := Int.le.dest hq
  have h := (K.shortComplexTruncLE_X₃_isSupportedOutside
    (ComplexShape.embeddingUpIntLE (q + k))).exactAt k
  rwa [show (ComplexShape.embeddingUpIntLE (q + k)).f k = q by simp] at h

/-- `K ⟶ τ_{>ℓ} K` induces an isomorphism on `H^q` for every `q > ℓ` (the source's defining
property). Catalogue: rt-def-truncation-functor. -/
theorem quasiIsoAt_πTruncGT (K : CochainComplex C ℤ) (ℓ q : ℤ) (hq : ℓ < q) :
    QuasiIsoAt (K.πTruncGT ℓ) q :=
  K.quasiIsoAt_shortComplexTruncLE_g (ComplexShape.embeddingUpIntLE ℓ) q
    (fun i ↦ by simp only [ComplexShape.embeddingUpIntLE_f]; omega)

/-- In degrees `q > ℓ` the truncation is `K^q` itself: `(K ⟶ τ_{>ℓ} K)^q` is an isomorphism (the
explicit model `⋯ → 0 → im d^ℓ → K^{ℓ+1} → ⋯`, not `coker d^ℓ` in degree `ℓ + 1`).
Catalogue: rt-def-truncation-functor. -/
theorem isIso_πTruncGT_f (K : CochainComplex C ℤ) (ℓ q : ℤ) (hq : ℓ < q) :
    IsIso ((K.πTruncGT ℓ).f q) :=
  ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).1
    (HomologicalComplex.shortComplexTruncLE_shortExact K (ComplexShape.embeddingUpIntLE ℓ))
      q).isIso_g_iff.2
    ((K.truncLE ℓ).isZero_of_isStrictlyLE ℓ q hq)

/-- The inclusion `X(i', j') ⟶ K` factors through `X(i, j) ⟶ K` for `i ≤ i'`, `j ≤ j'`.
Catalogue: rt-con-diagonal-filtration-functor-df-2a-dfa. -/
theorem bifiltrationι_factor (X : ℤ∞ᵒᵖ ⥤ ℤ∞ᵒᵖ ⥤ CochainComplex C ℤ) {i i' j j' : ℤ∞}
    (hi : i ≤ i') (hj : j ≤ j') :
    ((X.map (homOfLE hi).op).app (op j') ≫ (X.obj (op i)).map (homOfLE hj).op) ≫
      bifiltrationι X i j = bifiltrationι X i' j' := by
  simp only [bifiltrationι, Category.assoc, NatTrans.naturality_assoc, ← Functor.map_comp,
    ← NatTrans.comp_app_assoc]
  rfl

/-- `X(i', j') ⊂ X(i, j)` inside `K` for `i ≤ i'`, `j ≤ j'`.
Catalogue: rt-con-diagonal-filtration-functor-df-2a-dfa. -/
theorem imageSubobject_bifiltrationι_le (X : ℤ∞ᵒᵖ ⥤ ℤ∞ᵒᵖ ⥤ CochainComplex C ℤ) {i i' j j' : ℤ∞}
    (hi : i ≤ i') (hj : j ≤ j') :
    imageSubobject (bifiltrationι X i' j') ≤ imageSubobject (bifiltrationι X i j) :=
  imageSubobject_le _ (((X.map (homOfLE hi).op).app (op j') ≫ (X.obj (op i)).map (homOfLE hj).op) ≫
    factorThruImageSubobject _)
    (by rw [Category.assoc, imageSubobject_arrow_comp]; exact bifiltrationι_factor X hi hj)

/-- Every summand `F^i ∩ G^{p-i}` lies in `δ(F,G)^p`, for every `i ∈ ℤ` (not only in the window).
Catalogue: rt-con-diagonal-filtration-functor-df-2a-dfa. -/
theorem inter_le_diagonal (X : Bifiltered C) (p i : ℤ) :
    imageSubobject (bifiltrationι X.obj ⌜i⌝ ⌜p - i⌝) ≤ X.diagonal ⌜p⌝ := by
  dsimp only [Bifiltered.diagonal, WithBot.recBotCoe_coe, WithTop.recTopCoe_coe]
  by_cases hw : i ∈ Finset.Ioo (p - X.vanishingBound) X.vanishingBound
  · exact Finset.le_sup (f := X.diagonalTerm p) hw
  · rw [Finset.mem_Ioo] at hw
    have h : X.vanishingBound ≤ i ∨ X.vanishingBound ≤ p - i := by omega
    rw [(X.property.2.2.2.choose_spec.choose_spec.2.2 ⌜i⌝ ⌜p - i⌝
      (h.imp (fun h ↦ WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 h))
        (fun h ↦ WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 h)))).eq_of_src
      (bifiltrationι X.obj _ _) 0, imageSubobject_zero]
    exact bot_le

/-- Catalogue: rt-con-diagonal-filtration-functor-df-2a-dfa. -/
theorem diagonal_le_sup (X : Bifiltered C) (p i : ℤ) :
    X.diagonal ⌜p⌝ ≤ imageSubobject (bifiltrationι X.obj ⌜i⌝ ⊥) ⊔
      imageSubobject (bifiltrationι X.obj ⊥ ⌜p + 1 - i⌝) := by
  dsimp only [Bifiltered.diagonal, WithBot.recBotCoe_coe, WithTop.recTopCoe_coe]
  refine Finset.sup_le fun i' _ ↦ ?_
  dsimp only [Bifiltered.diagonalTerm]
  by_cases h : i ≤ i'
  · exact le_trans (imageSubobject_bifiltrationι_le X.obj
      (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 h)) (bot_le : ⊥ ≤ ⌜p - i'⌝)) le_sup_left
  · exact le_trans (imageSubobject_bifiltrationι_le X.obj (bot_le : ⊥ ≤ ⌜i'⌝)
      (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (by omega)) : ⌜p + 1 - i⌝ ≤ ⌜p - i'⌝))
      le_sup_right

/-- A morphism acts on `δ` by restricting its underlying chain map `K_X ⟶ K_Y`.
Catalogue: rt-con-diagonal-filtration-functor-df-2a-dfa. -/
theorem diagonalFiltration_map_app_arrow {X Y : Bifiltered C} (f : X ⟶ Y) (q : ℤ∞) :
    (diagonalFiltration.map f).app (op q) ≫ (Y.diagonal q).arrow =
      (X.diagonal q).arrow ≫ (f.hom.app (op ⊥)).app (op ⊥) := by
  change (Subobject.ofLE _ _ _ ≫ Subobject.pullbackπ _ _) ≫ _ = _
  rw [Category.assoc, (Subobject.isPullback _ _).w, Subobject.ofLE_arrow_assoc]

/-- Finiteness below: with `a` a bound of the bifiltration (`F^i = K` for `i ≤ a`, `G^j = K` for
`j ≤ a`), `δ(F,G)^p = K` for every `p ≤ 2a`.
Catalogue: rt-con-diagonal-filtration-functor-df-2a-dfa. -/
theorem diagonal_eq_top (X : Bifiltered C) (a : ℤ)
    (ha₁ : ∀ i j : ℤ∞, i ≤ ⌜a⌝ → IsIso ((X.obj.map (homOfLE (bot_le : ⊥ ≤ i)).op).app (op j)))
    (ha₂ : ∀ i j : ℤ∞, j ≤ ⌜a⌝ → IsIso ((X.obj.obj (op i)).map (homOfLE (bot_le : ⊥ ≤ j)).op))
    (p : ℤ) (hp : p ≤ 2 * a) : X.diagonal ⌜p⌝ = ⊤ := by
  have := ha₁ ⌜a⌝ ⌜p - a⌝ le_rfl
  have := ha₂ ⊥ ⌜p - a⌝ (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (by omega)))
  have : IsIso (bifiltrationι X.obj ⌜a⌝ ⌜p - a⌝) := by
    dsimp only [bifiltrationι]
    infer_instance
  refine eq_top_iff.2 (le_trans (le_of_eq ?_) (inter_le_diagonal X p a))
  rw [imageSubobject_mono, Subobject.mk_eq_top_of_isIso]

/-- Finiteness above: for any vanishing bound `b` of the bifiltration (`X(i, j) = 0` once `b ≤ i`
or `b ≤ j`), `δ(F,G)^p = 0` for every `p ≥ 2b - 1`.
Catalogue: rt-con-diagonal-filtration-functor-df-2a-dfa. -/
theorem diagonal_eq_bot (X : Bifiltered C) (b : ℤ)
    (hb : ∀ i j : ℤ∞, ⌜b⌝ ≤ i ∨ ⌜b⌝ ≤ j → IsZero ((X.obj.obj (op i)).obj (op j)))
    (p : ℤ) (hp : 2 * b - 1 ≤ p) : X.diagonal ⌜p⌝ = ⊥ := by
  refine eq_bot_iff.2 ?_
  dsimp only [Bifiltered.diagonal, WithBot.recBotCoe_coe, WithTop.recTopCoe_coe]
  refine Finset.sup_le fun i _ ↦ ?_
  change imageSubobject (bifiltrationι X.obj ⌜i⌝ ⌜p - i⌝) ≤ ⊥
  have h : b ≤ i ∨ b ≤ p - i := by omega
  rw [(hb ⌜i⌝ ⌜p - i⌝ (h.imp (fun h ↦ WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 h))
    (fun h ↦ WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 h)))).eq_of_src
      (bifiltrationι X.obj _ _) 0, imageSubobject_zero]

/-- `δ(F,G)^p` does not depend on the chosen vanishing bound: the sum over the window
`p - b' < i < b'` of any vanishing bound `b'` is the same.
Catalogue: rt-con-diagonal-filtration-functor-df-2a-dfa. -/
theorem diagonal_eq_sup (X : Bifiltered C) (b' : ℤ)
    (hb' : ∀ i j : ℤ∞, ⌜b'⌝ ≤ i ∨ ⌜b'⌝ ≤ j → IsZero ((X.obj.obj (op i)).obj (op j))) (p : ℤ) :
    X.diagonal ⌜p⌝ = (Finset.Ioo (p - b') b').sup (X.diagonalTerm p) := by
  refine le_antisymm ?_ (Finset.sup_le fun i _ ↦ inter_le_diagonal X p i)
  dsimp only [Bifiltered.diagonal, WithBot.recBotCoe_coe, WithTop.recTopCoe_coe]
  refine Finset.sup_le fun i _ ↦ ?_
  by_cases hw : i ∈ Finset.Ioo (p - b') b'
  · exact Finset.le_sup (f := X.diagonalTerm p) hw
  · rw [Finset.mem_Ioo] at hw
    have h : b' ≤ i ∨ b' ≤ p - i := by omega
    change imageSubobject (bifiltrationι X.obj ⌜i⌝ ⌜p - i⌝) ≤ _
    rw [(hb' ⌜i⌝ ⌜p - i⌝ (h.imp (fun h ↦ WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 h))
      (fun h ↦ WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 h)))).eq_of_src
        (bifiltrationι X.obj _ _) 0, imageSubobject_zero]
    exact bot_le

/-- `F^{k+1} Hom^n(K, L) ⊂ F^k Hom^n(K, L)`: the filtration is decreasing.
Catalogue: rt-con-rhom-bifiltered-derived-category. -/
theorem filtration_succ_le (X Y : ℤ∞ᵒᵖ ⥤ CochainComplex C ℤ) (k n : ℤ) :
    filtration X Y (k + 1) n ≤ filtration X Y k n := by
  intro z hz
  exact fun m p q hpq ↦ by
    obtain ⟨g, hg⟩ := hz m p q hpq
    refine ⟨g ≫ (Y.map (homOfLE (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (by omega)))).op).f q,
      Eq.trans ?_ hg⟩
    rw [Category.assoc, ← HomologicalComplex.comp_f, ← Functor.map_comp]
    rfl

/-- A morphism of filtered complexes is a degree-`0` cochain in `F^0 Hom(K, L)`.
Catalogue: rt-con-rhom-bifiltered-derived-category. -/
theorem ofHom_mem_filtration_zero {X Y : ℤ∞ᵒᵖ ⥤ CochainComplex C ℤ} (φ : X ⟶ Y) :
    Cochain.ofHom (φ.app (op ⊥)) ∈ filtration X Y 0 0 := fun m p q hpq ↦ by
  obtain rfl : p = q := by omega
  refine ⟨(φ.app (op ⌜m⌝)).f p ≫
    (Y.map (homOfLE (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (by omega)))).op).f p, ?_⟩
  simp only [Cochain.ofHom_v, Category.assoc, ← HomologicalComplex.comp_f, ← Functor.map_comp,
    NatTrans.naturality]
  rfl

/-- Each `F^k Hom(K, L)` is a subcomplex: stable under the differential `δ`.
Catalogue: rt-con-rhom-bifiltered-derived-category. -/
theorem δ_mem_filtration (X Y : ℤ∞ᵒᵖ ⥤ CochainComplex C ℤ) (k n : ℤ)
    (z : Cochain (X.obj (op ⊥)) (Y.obj (op ⊥)) n) (hz : z ∈ filtration X Y k n) :
    δ n (n + 1) z ∈ filtration X Y k (n + 1) := fun m p q hpq ↦ by
  obtain ⟨g₁, h₁⟩ := hz m p (p + n) rfl
  obtain ⟨g₂, h₂⟩ := hz m (p + 1) q (by omega)
  refine ⟨g₁ ≫ (Y.obj _).d (p + n) q + (n + 1).negOnePow • ((X.obj _).d p (p + 1) ≫ g₂), ?_⟩
  rw [δ_v n (n + 1) rfl z p q hpq (p + n) (p + 1) (by omega) rfl]
  refine (Preadditive.add_comp _ _ _ _ _ _).trans
    (Eq.trans ?_ (Preadditive.comp_add _ _ _ _ _ _).symm)
  congr 1
  · rw [Category.assoc, ← HomologicalComplex.Hom.comm, reassoc_of% h₁]
  · rw [Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc, h₂, ← Category.assoc,
      ← HomologicalComplex.Hom.comm, Category.assoc]

/-- Finiteness below, for `K`, `L` finitely filtered (`F^i K = 0` for `i ≥ b_K`, `F^i L = L` for
`i ≤ a_L`): `F^k Hom^n(K, L) = Hom^n(K, L)` for every `k ≤ a_L - b_K + 1` (the sharp bound; in
particular for `k ≤ a_L - b_K`).
Catalogue: rt-con-rhom-bifiltered-derived-category. -/
theorem filtration_eq_top_of_le (X Y : Filtered C) (aY bX : ℤ)
    (hY : ∀ i : ℤ∞, i ≤ ⌜aY⌝ → IsIso (Y.obj.map (homOfLE (bot_le : ⊥ ≤ i)).op))
    (hX : ∀ i : ℤ∞, ⌜bX⌝ ≤ i → IsZero (X.obj.obj (op i))) (k n : ℤ) (hk : k ≤ aY - bX + 1) :
    filtration X.obj Y.obj k n = ⊤ := by
  refine eq_top_iff.2 fun z _ m p q hpq ↦ ?_
  by_cases hm : bX ≤ m
  · exact ⟨0, ((HomologicalComplex.eval C _ p).map_isZero
      (hX _ (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 hm)))).eq_of_src _ _⟩
  · have := hY ⌜m + k⌝ (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (by omega)))
    exact ⟨(X.obj.map (homOfLE (bot_le : ⊥ ≤ ⌜m⌝)).op).f p ≫ z.v p q hpq ≫
      inv ((Y.obj.map (homOfLE (bot_le : ⊥ ≤ ⌜m + k⌝)).op).f q),
      by simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩

/-- Finiteness above, for `K`, `L` finitely filtered (`F^i K = K` for `i ≤ a_K`, `F^i L = 0` for
`i ≥ b_L`): `F^k Hom^n(K, L) = 0` for every `k ≥ b_L - a_K`.
Catalogue: rt-con-rhom-bifiltered-derived-category. -/
theorem filtration_eq_bot_of_le (X Y : Filtered C) (aX bY : ℤ)
    (hX : ∀ i : ℤ∞, i ≤ ⌜aX⌝ → IsIso (X.obj.map (homOfLE (bot_le : ⊥ ≤ i)).op))
    (hY : ∀ i : ℤ∞, ⌜bY⌝ ≤ i → IsZero (Y.obj.obj (op i))) (k n : ℤ) (hk : bY - aX ≤ k) :
    filtration X.obj Y.obj k n = ⊥ := by
  refine eq_bot_iff.2 fun z hz ↦ (AddSubgroup.mem_bot).2 <| Cochain.ext _ _ fun p q hpq ↦ ?_
  obtain ⟨g, hg⟩ := hz aX p q hpq
  have := hX ⌜aX⌝ le_rfl
  have hYz : IsZero ((Y.obj.obj (op ⌜aX + k⌝)).X q) := (HomologicalComplex.eval C _ q).map_isZero
    (hY _ (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (by omega))))
  rw [hYz.eq_of_tgt g 0, zero_comp] at hg
  rw [Cochain.zero_v, ← cancel_epi ((X.obj.map (homOfLE (bot_le : ⊥ ≤ ⌜aX⌝)).op).f p), ← hg,
    comp_zero]

/-- `F^{-∞}` of the filtered Hom complex is Mathlib's `HomComplex K L`, differential included:
`(filteredHomComplex X Y).obj (op ⊥) ≅ HomComplex (X(-∞)) (Y(-∞))` as cochain complexes.
Catalogue: rt-con-rhom-bifiltered-derived-category. -/
theorem nonempty_filteredHomComplex_obj_bot_iso (X Y : ℤ∞ᵒᵖ ⥤ CochainComplex C ℤ) :
    Nonempty ((filteredHomComplex X Y).obj (op ⊥) ≅
      HomComplex (X.obj (op ⊥)) (Y.obj (op ⊥))) :=
  ⟨HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (AddSubgroup.topEquiv
      (G := Cochain (X.obj (op ⊥)) (Y.obj (op ⊥)) n)).toAddCommGrpIso)
    (fun _ _ _ ↦ rfl)⟩

/-- The differential of `F^q Hom(K, L)` is the restriction of Mathlib's `δ`.
Catalogue: rt-con-rhom-bifiltered-derived-category. -/
theorem filtrationComplex_d_apply (X Y : ℤ∞ᵒᵖ ⥤ CochainComplex C ℤ) (q : ℤ∞) (n m : ℤ)
    (z : extendedFiltration X Y q n) :
    (((filtrationComplex X Y q).d n m).hom z : extendedFiltration X Y q m).1 = δ n m z.1 :=
  rfl

/-- The degree-`n` group of `F^k Hom(K, L)` (`k ∈ ℤ`) is `filtration X Y k n`.
Catalogue: rt-con-rhom-bifiltered-derived-category. -/
theorem filteredHomComplex_obj_X (X Y : ℤ∞ᵒᵖ ⥤ CochainComplex C ℤ) (k n : ℤ) :
    ((filteredHomComplex X Y).obj (op ⌜k⌝)).X n = AddCommGrpCat.of (filtration X Y k n) :=
  rfl

/-- `F^{+∞} Hom(K, L) = 0`.
Catalogue: rt-con-rhom-bifiltered-derived-category. -/
theorem isZero_filteredHomComplex_obj_top (X Y : ℤ∞ᵒᵖ ⥤ CochainComplex C ℤ) :
    IsZero ((filteredHomComplex X Y).obj (op ⊤)) := by
  refine (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun n ↦ ?_)
  have : Subsingleton (⊥ : AddSubgroup (Cochain (X.obj (op ⊥)) (Y.obj (op ⊥)) n)) :=
    ⟨fun z z' ↦ Subtype.ext ((AddSubgroup.mem_bot.1 z.2).trans (AddSubgroup.mem_bot.1 z'.2).symm)⟩
  exact (@AddCommGrpCat.isZero_of_subsingleton
    (AddCommGrpCat.of (⊥ : AddSubgroup (Cochain (X.obj (op ⊥)) (Y.obj (op ⊥)) n))) this).eq_of_src
      _ _

/-- A morphism `φ : X ⟶ Y` of filtered complexes is a degree-`0` cocycle of `F^0 Hom(K, L)`.
Catalogue: rt-con-rhom-bifiltered-derived-category. -/
theorem exists_filtrationComplex_cocycle_ofHom {X Y : ℤ∞ᵒᵖ ⥤ CochainComplex C ℤ} (φ : X ⟶ Y) :
    ∃ z : extendedFiltration X Y ⌜0⌝ 0,
      (z : Cochain (X.obj (op ⊥)) (Y.obj (op ⊥)) 0) = Cochain.ofHom (φ.app (op ⊥)) ∧
        ((filtrationComplex X Y ⌜0⌝).d 0 1).hom z = 0 := by
  refine ⟨⟨Cochain.ofHom (φ.app (op ⊥)), fun m p q hpq ↦ ?_⟩, rfl,
    Subtype.ext (δ_ofHom (φ.app (op ⊥)))⟩
  obtain rfl : p = q := by omega
  refine ⟨(φ.app (op ⌜m⌝)).f p ≫
    (Y.map (homOfLE (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (by omega)))).op).f p, ?_⟩
  simp only [Cochain.ofHom_v, Category.assoc, ← HomologicalComplex.comp_f, ← Functor.map_comp,
    NatTrans.naturality]
  rfl

end CochainComplex.BifilteredSanity
