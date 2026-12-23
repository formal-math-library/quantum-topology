import Canon.Algebra.Homology.DerivedCategory.Filtered
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.Embedding.TruncLEHomology
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.Data.Int.Interval

universe v u

open CategoryTheory Limits Opposite

/-- `ℤ̄ = ℤ ∪ {-∞, +∞}`. -/
local notation "ℤ∞" => WithBot (WithTop ℤ)

/-- An integer as an element of `ℤ̄`. -/
local notation "⌜" n "⌝" => (((n : ℤ) : WithTop ℤ) : WithBot (WithTop ℤ))

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The good truncation `τ_{>ℓ} K`: the quotient of `K` by `τ_{≤ℓ} K`, i.e. the complex
`⋯ → 0 → im(d^ℓ) → K^{ℓ+1} → ⋯` with `im(d^ℓ) = K^ℓ / ker d^ℓ` in degree `ℓ`.
See more: Nadler–Zaslow, *Constructible sheaves and the Fukaya category*, §4.2, unnumbered.
Catalogue: rt-def-truncation-functor. -/
noncomputable def truncGT (K : CochainComplex C ℤ) (n : ℤ) : CochainComplex C ℤ :=
  cokernel (K.ιTruncLE n)

/-- The natural map `K ⟶ τ_{>ℓ} K`.
See more: Nadler–Zaslow, *Constructible sheaves and the Fukaya category*, §4.2, unnumbered.
Catalogue: rt-def-truncation-functor. -/
noncomputable def πTruncGT (K : CochainComplex C ℤ) (n : ℤ) : K ⟶ K.truncGT n :=
  cokernel.π _

variable (C) in
/-- The truncation functor `τ_{>ℓ}`, `K ↦ coker(τ_{≤ℓ} K ⟶ K)`.
See more: Nadler–Zaslow, *Constructible sheaves and the Fukaya category*, §4.2, unnumbered.
Catalogue: rt-def-truncation-functor. -/
noncomputable def truncGTFunctor (n : ℤ) : CochainComplex C ℤ ⥤ CochainComplex C ℤ :=
  { obj := fun K ↦ Arrow.mk (K.ιTruncLE n)
    map := fun φ ↦ Arrow.homMk (truncLEMap φ n) φ } ⋙ Limits.coker _

/-- The inclusion `X(i, j) = F^i ∩ G^j ⟶ X(-∞, -∞) = K` of a bifiltration diagram.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Formula (3.1.2.8).
Catalogue: rt-con-diagonal-filtration-functor-df-2a-dfa. -/
noncomputable def bifiltrationι (X : ℤ∞ᵒᵖ ⥤ ℤ∞ᵒᵖ ⥤ CochainComplex C ℤ) (i j : ℤ∞) :
    (X.obj (op i)).obj (op j) ⟶ (X.obj (op ⊥)).obj (op ⊥) :=
  (X.map (homOfLE (bot_le : ⊥ ≤ i)).op).app (op j) ≫
    (X.obj (op ⊥)).map (homOfLE (bot_le : ⊥ ≤ j)).op

/-- A chosen vanishing bound `b` of a finite bifiltration: `X(i, j) = 0` once `b ≤ i` or `b ≤ j`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Formula (3.1.2.8).
Catalogue: rt-con-diagonal-filtration-functor-df-2a-dfa. -/
noncomputable def Bifiltered.vanishingBound (X : Bifiltered C) : ℤ :=
  X.property.2.2.2.choose_spec.choose

/-- The summand `F^i ∩ G^{p-i}` of `δ(F,G)^p`, as a subobject of `K = X(-∞,-∞)`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Formula (3.1.2.8).
Catalogue: rt-con-diagonal-filtration-functor-df-2a-dfa. -/
noncomputable def Bifiltered.diagonalTerm (X : Bifiltered C) (p i : ℤ) :
    Subobject ((X.obj.obj (op ⊥)).obj (op ⊥)) :=
  imageSubobject (bifiltrationι X.obj ⌜i⌝ ⌜p - i⌝)

/-- The diagonal filtration `δ(F,G)^p = Σ_{i+j=p} F^i ∩ G^j ⊂ K` (`p ∈ ℤ`), with `δ^{-∞} = K`
and `δ^{+∞} = 0`; the summands with `i ∉ (p - b, b)` vanish, `b` the vanishing bound.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Formula (3.1.2.8).
Catalogue: rt-con-diagonal-filtration-functor-df-2a-dfa. -/
noncomputable def Bifiltered.diagonal (X : Bifiltered C) (q : ℤ∞) :
    Subobject ((X.obj.obj (op ⊥)).obj (op ⊥)) :=
  WithBot.recBotCoe (C := fun _ ↦ Subobject ((X.obj.obj (op ⊥)).obj (op ⊥))) ⊤
    (WithTop.recTopCoe (C := fun _ ↦ Subobject ((X.obj.obj (op ⊥)).obj (op ⊥))) ⊥ fun p ↦
      (Finset.Ioo (p - X.vanishingBound) X.vanishingBound).sup (X.diagonalTerm p)) q

/-- The inclusion `F^i ∩ G^{j'} ⟶ F^i ∩ G^j` (`j ≤ j'`) of images in `K = X(-∞,-∞)`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Formula (3.1.2.8).
Catalogue: rt-con-diagonal-filtration-functor-df-2a-dfa. -/
noncomputable def bifiltrationImageOfLE (X : ℤ∞ᵒᵖ ⥤ ℤ∞ᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ∞)
    {j j' : ℤ∞} (h : j ≤ j') :
    (imageSubobject (bifiltrationι X i j') : CochainComplex C ℤ) ⟶
      imageSubobject (bifiltrationι X i j) :=
  Subobject.ofLE _ _ (by
    rw [show bifiltrationι X i j' = (X.obj (op i)).map (homOfLE h).op ≫ bifiltrationι X i j by
      simp only [bifiltrationι, NatTrans.naturality_assoc, ← Functor.map_comp]; rfl]
    exact imageSubobject_comp_le _ _)

/-- The inclusion `F^i ∩ G^{p-i} ⟶ δ(F,G)^p` of a summand of `δ^p`, for every `i ∈ ℤ` (the summands
with `i` outside the window `p - b < i < b`, `b` the vanishing bound, are zero).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Formula (3.1.2.8).
Catalogue: rt-con-diagonal-filtration-functor-df-2a-dfa. -/
noncomputable def Bifiltered.diagonalι (X : Bifiltered C) (p i : ℤ) :
    (X.diagonalTerm p i : CochainComplex C ℤ) ⟶ X.diagonal ⌜p⌝ :=
  Subobject.ofLE _ _ (by
    have hzero : ∀ i j : ℤ, X.vanishingBound ≤ i ∨ X.vanishingBound ≤ j →
        imageSubobject (bifiltrationι X.obj ⌜i⌝ ⌜j⌝) = ⊥ := fun i j h ↦ by
      rw [(X.property.2.2.2.choose_spec.choose_spec.2.2 ⌜i⌝ ⌜j⌝
        (h.imp (fun h ↦ WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 h))
          (fun h ↦ WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 h)))).eq_of_src
        (bifiltrationι X.obj _ _) 0, imageSubobject_zero]
    dsimp only [Bifiltered.diagonal, WithBot.recBotCoe_coe, WithTop.recTopCoe_coe]
    by_cases hw : i ∈ Finset.Ioo (p - X.vanishingBound) X.vanishingBound
    · exact Finset.le_sup (f := X.diagonalTerm p) hw
    · refine (hzero _ _ ?_).trans_le bot_le
      rw [Finset.mem_Ioo] at hw
      omega)

/-- `δ(F,G)` as an antitone map `ℤ̄ → Subobject K`, `q ↦ δ^q`: `δ^{q'} ⊂ δ^q` for `q ≤ q'`, since
each summand `F^i ∩ G^{q'-i}` of `δ^{q'}` lies in the summand `F^i ∩ G^{q-i}` of `δ^q`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Formula (3.1.2.8).
Catalogue: rt-con-diagonal-filtration-functor-df-2a-dfa. -/
noncomputable def Bifiltered.diagonalOrderHom (X : Bifiltered C) :
    ℤ∞ →o (Subobject ((X.obj.obj (op ⊥)).obj (op ⊥)))ᵒᵈ where
  toFun q := OrderDual.toDual (X.diagonal q)
  monotone' lo hi h := by
    refine OrderDual.toDual_le_toDual.2 ?_
    induction lo using WithBot.recBotCoe with
    | bot => exact le_top
    | coe lo =>
      induction hi using WithBot.recBotCoe with
      | bot => exact absurd h (by simp only [le_bot_iff, WithBot.coe_ne_bot, not_false_eq_true])
      | coe hi =>
        induction hi using WithTop.recTopCoe with
        | top => exact bot_le
        | coe hi =>
          induction lo using WithTop.recTopCoe with
          | top => exact absurd h (by
              simp only [WithBot.coe_top, top_le_iff, WithBot.coe_eq_top, WithTop.coe_ne_top,
                not_false_eq_true])
          | coe lo =>
            have h' : lo ≤ hi := by simpa only [WithBot.coe_le_coe, WithTop.coe_le_coe] using h
            conv_lhs =>
              dsimp only [Bifiltered.diagonal, WithBot.recBotCoe_coe, WithTop.recTopCoe_coe]
            refine Finset.sup_le fun i _ ↦ le_trans (Subobject.le_of_comm
              (bifiltrationImageOfLE X.obj ⌜i⌝ (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 ?_)))
              (Subobject.ofLE_arrow _)) (Subobject.le_of_comm (X.diagonalι lo i)
                (Subobject.ofLE_arrow _))
            omega

/-- The restriction `F_X^i ∩ G_X^j ⟶ f^*(δ_Y^p)` of the underlying chain map `K_X ⟶ K_Y` of a
morphism of bifiltered complexes, when `F_Y^i ∩ G_Y^j ⊂ δ_Y^p`: `f` maps `F_X^i ∩ G_X^j` into
`F_Y^i ∩ G_Y^j`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Formula (3.1.2.8).
Catalogue: rt-con-diagonal-filtration-functor-df-2a-dfa. -/
noncomputable def Bifiltered.diagonalTermMap {X Y : Bifiltered C} (f : X ⟶ Y) (p i j : ℤ)
    (hle : imageSubobject (bifiltrationι Y.obj ⌜i⌝ ⌜j⌝) ≤ Y.diagonal ⌜p⌝) :
    (imageSubobject (bifiltrationι X.obj ⌜i⌝ ⌜j⌝) : CochainComplex C ℤ) ⟶
      (Subobject.pullback ((f.hom.app (op ⊥)).app (op ⊥))).obj (Y.diagonal ⌜p⌝) :=
  Subobject.ofLE _ _ (imageSubobject_le _ ((Subobject.isPullback _ _).lift
    ((Y.diagonal ⌜p⌝).factorThru (bifiltrationι X.obj ⌜i⌝ ⌜j⌝ ≫ (f.hom.app (op ⊥)).app (op ⊥))
      (Subobject.factors_of_le _ hle (by
        rw [show bifiltrationι X.obj ⌜i⌝ ⌜j⌝ ≫ (f.hom.app (op ⊥)).app (op ⊥) =
            (f.hom.app (op ⌜i⌝)).app (op ⌜j⌝) ≫ bifiltrationι Y.obj ⌜i⌝ ⌜j⌝ by
          simp only [bifiltrationι, homOfLE_leOfHom, Category.assoc, NatTrans.naturality,
            NatTrans.naturality_app_assoc]]
        exact imageSubobject_factors_comp_self _ _)))
    (bifiltrationι X.obj ⌜i⌝ ⌜j⌝) (by simp only [Subobject.factorThru_arrow]))
    (IsPullback.lift_snd _ _ _ _))

/-- The restriction `δ_X^q ⟶ δ_Y^q` of the underlying chain map `K_X ⟶ K_Y` of a morphism of
bifiltered complexes: each summand `F_X^i ∩ G_X^j` maps into `F_Y^i ∩ G_Y^j`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Formula (3.1.2.8).
Catalogue: rt-con-diagonal-filtration-functor-df-2a-dfa. -/
noncomputable def Bifiltered.diagonalMap {X Y : Bifiltered C} (f : X ⟶ Y) (q : ℤ∞) :
    (X.diagonal q : CochainComplex C ℤ) ⟶ Y.diagonal q :=
  have key : X.diagonal q ≤
      (Subobject.pullback ((f.hom.app (op ⊥)).app (op ⊥))).obj (Y.diagonal q) := by
    induction q using WithBot.recBotCoe with
    | bot => exact le_top.trans (Subobject.pullback_top _).ge
    | coe q =>
      induction q using WithTop.recTopCoe with
      | top => exact bot_le
      | coe p =>
        conv_lhs =>
          dsimp only [Bifiltered.diagonal, WithBot.recBotCoe_coe, WithTop.recTopCoe_coe]
        exact Finset.sup_le fun i _ ↦ Subobject.le_of_comm (Bifiltered.diagonalTermMap f p i _
          (Subobject.le_of_comm (Y.diagonalι p i) (Subobject.ofLE_arrow _)))
          (Subobject.ofLE_arrow _)
  Subobject.ofLE _ _ key ≫ Subobject.pullbackπ _ _

/-- The filtration diagram `q ↦ δ(F,G)^q` (`q ∈ ℤ̄`), with the inclusions `δ^{q'} ⊂ δ^q` (`q ≤ q'`)
as transition maps.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Formula (3.1.2.8).
Catalogue: rt-con-diagonal-filtration-functor-df-2a-dfa. -/
noncomputable def Bifiltered.diagonalFunctor (X : Bifiltered C) :
    ℤ∞ᵒᵖ ⥤ CochainComplex C ℤ where
  obj q := (X.diagonal q.unop : CochainComplex C ℤ)
  map {q q'} h := Subobject.ofLE (X.diagonal q.unop) (X.diagonal q'.unop)
    (OrderDual.toDual_le_toDual.1 (X.diagonalOrderHom.monotone (leOfHom h.unop)))
  map_id _ := Subobject.ofLE_refl _
  map_comp _ _ := (Subobject.ofLE_comp_ofLE _ _ _ _ _).symm

/-- The morphism of filtration diagrams `δ(F_X,G_X) ⟶ δ(F_Y,G_Y)` induced by a morphism of
bifiltered complexes: `diagonalMap` in each `q ∈ ℤ̄`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Formula (3.1.2.8).
Catalogue: rt-con-diagonal-filtration-functor-df-2a-dfa. -/
noncomputable def Bifiltered.diagonalNatTrans {X Y : Bifiltered C} (f : X ⟶ Y) :
    X.diagonalFunctor ⟶ Y.diagonalFunctor where
  app q := Bifiltered.diagonalMap f q.unop
  naturality _ _ _ := by
    change Subobject.ofLE _ _ _ ≫ Bifiltered.diagonalMap f _ =
      Bifiltered.diagonalMap f _ ≫ Subobject.ofLE _ _ _
    rw [← cancel_mono (Subobject.arrow _)]
    simp only [Bifiltered.diagonalMap, Category.assoc,
      (Subobject.isPullback _ _).w, Subobject.ofLE_arrow_assoc, Subobject.ofLE_arrow]

/-- The diagonal filtration functor `(K, F, G) ↦ (K, δ(F, G))`, from finite bifiltrations to
filtration diagrams `ℤ̄ᵒᵖ ⥤ C(A)`; a morphism acts by restricting its underlying chain map.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Formula (3.1.2.8).
Catalogue: rt-con-diagonal-filtration-functor-df-2a-dfa. -/
noncomputable def diagonalFiltration : Bifiltered C ⥤ (ℤ∞ᵒᵖ ⥤ CochainComplex C ℤ) where
  obj X := X.diagonalFunctor
  map f := Bifiltered.diagonalNatTrans f
  map_id X := NatTrans.ext (funext fun q ↦ (cancel_mono (Subobject.arrow _)).1 (by
    change (Subobject.ofLE _ _ _ ≫ Subobject.pullbackπ _ _) ≫ _ = 𝟙 _ ≫ _
    rw [Category.assoc, (Subobject.isPullback _ _).w, Subobject.ofLE_arrow_assoc,
      Category.id_comp]
    exact Category.comp_id _))
  map_comp f g := NatTrans.ext (funext fun q ↦ (cancel_mono (Subobject.arrow _)).1 (by
    change (Subobject.ofLE _ _ _ ≫ Subobject.pullbackπ _ _) ≫ _ =
      ((Subobject.ofLE _ _ _ ≫ Subobject.pullbackπ _ _) ≫
        (Subobject.ofLE _ _ _ ≫ Subobject.pullbackπ _ _)) ≫ _
    simp only [Category.assoc, (Subobject.isPullback _ _).w, Subobject.ofLE_arrow_assoc,
      (Subobject.isPullback _ _).w_assoc]
    rfl))

/-- A lower bound of `δ(F,G)`: an integer `p₀` with `δ^q = K` for every `q ≤ p₀` in `ℤ̄`
(`p₀ = 2a - 1`, with `a` the bound of the bifiltration: `F^i = K`, `G^j = K` for `i, j ≤ a`).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Formula (3.1.2.8).
Catalogue: rt-con-diagonal-filtration-functor-df-2a-dfa. -/
noncomputable def Bifiltered.diagonalLowerBound (X : Bifiltered C) :
    {p₀ : ℤ // ∀ q : ℤ∞, q ≤ ⌜p₀⌝ → X.diagonal q = ⊤} :=
  ⟨2 * X.property.2.2.2.choose - 1, fun q hq ↦ by
    induction q using WithBot.recBotCoe with
    | bot => rfl
    | coe q =>
      induction q using WithTop.recTopCoe with
      | top => exact absurd hq (by
          simp only [WithBot.coe_le_coe, top_le_iff, WithTop.coe_ne_top, not_false_eq_true])
      | coe p =>
        have hp : p ≤ 2 * X.property.2.2.2.choose - 1 := by
          simpa only [WithBot.coe_le_coe, WithTop.coe_le_coe] using hq
        obtain ⟨hiso₁, hiso₂, -⟩ := X.property.2.2.2.choose_spec.choose_spec
        generalize X.property.2.2.2.choose = a at hp hiso₁ hiso₂
        have htop : ∀ j : ℤ, j ≤ a → imageSubobject (bifiltrationι X.obj ⌜a⌝ ⌜j⌝) = ⊤ :=
          fun j hj ↦ by
            have := hiso₁ ⌜a⌝ ⌜j⌝ le_rfl
            have := hiso₂ ⊥ ⌜j⌝ (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 hj))
            have : IsIso (bifiltrationι X.obj ⌜a⌝ ⌜j⌝) := by
              dsimp only [bifiltrationι]
              infer_instance
            rw [imageSubobject_mono, Subobject.mk_eq_top_of_isIso]
        refine eq_top_iff.2 ((htop _ ?_).ge.trans
          (Subobject.le_of_comm (X.diagonalι p a) (Subobject.ofLE_arrow _)))
        omega⟩

/-- An upper bound of `δ(F,G)`: an integer `p₁` with `δ^q = 0` for every `q ≥ p₁` in `ℤ̄`
(`p₁ = 2b - 1`, with `b` the vanishing bound: `X(i, j) = 0` once `b ≤ i` or `b ≤ j`).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Formula (3.1.2.8).
Catalogue: rt-con-diagonal-filtration-functor-df-2a-dfa. -/
noncomputable def Bifiltered.diagonalUpperBound (X : Bifiltered C) :
    {p₁ : ℤ // ∀ q : ℤ∞, ⌜p₁⌝ ≤ q → X.diagonal q = ⊥} :=
  ⟨2 * X.vanishingBound - 1, fun q hq ↦ by
    induction q using WithBot.recBotCoe with
    | bot => exact absurd hq (by simp only [le_bot_iff, WithBot.coe_ne_bot, not_false_eq_true])
    | coe q =>
      induction q using WithTop.recTopCoe with
      | top => rfl
      | coe p =>
        have hp : 2 * X.vanishingBound - 1 ≤ p := by
          simpa only [WithBot.coe_le_coe, WithTop.coe_le_coe] using hq
        have hzero : ∀ i j : ℤ, X.vanishingBound ≤ i ∨ X.vanishingBound ≤ j →
            imageSubobject (bifiltrationι X.obj ⌜i⌝ ⌜j⌝) = ⊥ := fun i j h ↦ by
          rw [(X.property.2.2.2.choose_spec.choose_spec.2.2 ⌜i⌝ ⌜j⌝
            (h.imp (fun h ↦ WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 h))
              (fun h ↦ WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 h)))).eq_of_src
            (bifiltrationι X.obj _ _) 0, imageSubobject_zero]
        refine eq_bot_iff.2 ?_
        dsimp only [Bifiltered.diagonal, WithBot.recBotCoe_coe, WithTop.recTopCoe_coe]
        refine Finset.sup_le fun i _ ↦ (hzero _ _ ?_).le
        omega⟩

/-- The diagonal filtration functor `(K, F, G) ↦ (K, δ(F, G))` into finitely filtered complexes:
`δ` has mono transition maps, `δ^p = K` for `p ≪ 0` and `δ^p = 0` for `p ≫ 0` (with `a`, `b` the
bounds of the bifiltration, `δ^p = K` once `p < 2a` and `δ^p = 0` once `p ≥ 2b - 1`).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Formula (3.1.2.8).
Catalogue: rt-con-diagonal-filtration-functor-df-2a-dfa. -/
noncomputable def diagonalFiltered : Bifiltered C ⥤ Filtered C :=
  (IsFiniteFiltration C).lift diagonalFiltration fun X ↦ by
    refine ⟨fun i j h ↦ ?_, X.diagonalLowerBound, X.diagonalUpperBound, fun i hi ↦ ?_,
      fun i hi ↦ ?_⟩
    · change Mono (Subobject.ofLE _ _ _)
      infer_instance
    · change IsIso (Subobject.ofLE _ _ _)
      exact ⟨Subobject.ofLE _ _ (le_top.trans (X.diagonalLowerBound.2 i hi).ge),
        by simp only [Subobject.ofLE_comp_ofLE, Subobject.ofLE_refl],
        by simp only [Subobject.ofLE_comp_ofLE, Subobject.ofLE_refl]⟩
    · change IsZero ((X.diagonal i : CochainComplex C ℤ))
      rw [X.diagonalUpperBound.2 i hi]
      exact (isZero_zero _).of_iso Subobject.botCoeIsoZero

namespace HomComplex
variable (X Y : ℤ∞ᵒᵖ ⥤ CochainComplex C ℤ)

/-- The filtration `F^k Hom^n(K, L)` of the Hom complex of filtered complexes `K = X(-∞)`,
`L = Y(-∞)`: the degree-`n` cochains `f = (f_p : K^p ⟶ L^{p+n})` with `f(F^m K) ⊂ F^{m+k} L` for
all `m ∈ ℤ`. The filtered complex `Hom(K, L)` is Mathlib's `HomComplex K L` with this filtration.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.3.
Catalogue: rt-con-rhom-bifiltered-derived-category. -/
def filtration (k n : ℤ) : AddSubgroup (Cochain (X.obj (op ⊥)) (Y.obj (op ⊥)) n) where
  carrier := {z | ∀ (m p q : ℤ) (hpq : p + n = q),
    ∃ g : (X.obj (op ⌜m⌝)).X p ⟶ (Y.obj (op ⌜m + k⌝)).X q,
      g ≫ (Y.map (homOfLE (bot_le : ⊥ ≤ ⌜m + k⌝)).op).f q =
        (X.map (homOfLE (bot_le : ⊥ ≤ ⌜m⌝)).op).f p ≫ z.v p q hpq}
  add_mem' {a b} ha hb m p q hpq := by
    obtain ⟨g₁, h₁⟩ := ha m p q hpq
    obtain ⟨g₂, h₂⟩ := hb m p q hpq
    exact ⟨g₁ + g₂, (Preadditive.add_comp _ _ _ _ _ _).trans
      ((congrArg₂ (· + ·) h₁ h₂).trans
        (by simp only [homOfLE_leOfHom, Cochain.add_v, Preadditive.comp_add]))⟩
  zero_mem' _ _ _ _ := ⟨0, Limits.zero_comp.trans
    (by simp only [homOfLE_leOfHom, Cochain.zero_v, comp_zero])⟩
  neg_mem' {a} ha m p q hpq := by
    obtain ⟨g, h⟩ := ha m p q hpq
    exact ⟨-g, (Preadditive.neg_comp _ _).trans ((congrArg Neg.neg h).trans
      (by simp only [homOfLE_leOfHom, Cochain.neg_v, Preadditive.comp_neg]))⟩

/-- `F^q Hom^n(K, L)` for `q ∈ ℤ̄`: all of `Hom^n(K, L)` at `q = -∞`, `filtration X Y k n` at
`q = k ∈ ℤ`, and `0` at `q = +∞`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.3.
Catalogue: rt-con-rhom-bifiltered-derived-category. -/
def extendedFiltration (q : ℤ∞) (n : ℤ) :
    AddSubgroup (Cochain (X.obj (op ⊥)) (Y.obj (op ⊥)) n) :=
  WithBot.recBotCoe (C := fun _ ↦ AddSubgroup (Cochain (X.obj (op ⊥)) (Y.obj (op ⊥)) n)) ⊤
    (WithTop.recTopCoe (C := fun _ ↦ AddSubgroup (Cochain (X.obj (op ⊥)) (Y.obj (op ⊥)) n)) ⊥
      fun k ↦ filtration X Y k n) q

/-- The differential `δ : F^k Hom^n(K, L) → F^k Hom^{n+1}(K, L)` (`k ∈ ℤ`), the restriction of
Mathlib's `δ`: if `f` maps `F^m K` into `F^{m+k} L`, so does `δ f = d ∘ f ± f ∘ d`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.3.
Catalogue: rt-con-rhom-bifiltered-derived-category. -/
noncomputable def filtrationδ (k n : ℤ) : filtration X Y k n →+ filtration X Y k (n + 1) :=
  ((δ_hom ℤ (X.obj (op ⊥)) (Y.obj (op ⊥)) n (n + 1)).toAddMonoidHom.comp
    (filtration X Y k n).subtype).codRestrict _ fun ⟨z, hz⟩ ↦ by
    change δ n (n + 1) z ∈ filtration X Y k (n + 1)
    intro m p q hpq
    obtain ⟨g₁, h₁⟩ := hz m p (p + n) rfl
    obtain ⟨g₂, h₂⟩ := hz m (p + 1) q (by omega)
    refine ⟨g₁ ≫ (Y.obj _).d (p + n) q +
      (n + 1).negOnePow • ((X.obj _).d p (p + 1) ≫ g₂), ?_⟩
    rw [δ_v n (n + 1) rfl z p q hpq (p + n) (p + 1) (by omega) rfl]
    refine (Preadditive.add_comp _ _ _ _ _ _).trans
      (Eq.trans ?_ (Preadditive.comp_add _ _ _ _ _ _).symm)
    congr 1
    · rw [Category.assoc, ← HomologicalComplex.Hom.comm, reassoc_of% h₁]
    · simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc, h₂,
        HomologicalComplex.Hom.comm_assoc]

/-- The differential `δ : F^q Hom^n(K, L) → F^q Hom^m(K, L)` of `F^q Hom(K, L)` (`q ∈ ℤ̄`): the
restriction of Mathlib's `δ`, under which each `F^q Hom(K, L)` is stable (`filtrationδ` for
`q ∈ ℤ`).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.3.
Catalogue: rt-con-rhom-bifiltered-derived-category. -/
def filtrationComplexD (q : ℤ∞) (n m : ℤ) :
    extendedFiltration X Y q n →+ extendedFiltration X Y q m :=
  ((δ_hom ℤ (X.obj (op ⊥)) (Y.obj (op ⊥)) n m).toAddMonoidHom.comp
    (extendedFiltration X Y q n).subtype).codRestrict _ fun ⟨z, hz⟩ ↦ by
    change δ n m z ∈ extendedFiltration X Y q m
    by_cases hnm : n + 1 = m
    · subst hnm
      induction q using WithBot.recBotCoe with
      | bot => exact AddSubgroup.mem_top _
      | coe q =>
        induction q using WithTop.recTopCoe with
        | top =>
          rw [(AddSubgroup.mem_bot).1 hz, δ_zero]
          exact zero_mem _
        | coe k => exact (filtrationδ X Y k n ⟨z, hz⟩).2
    · rw [δ_shape n m hnm z]
      exact zero_mem _

/-- `F^q Hom(K, L)` (`q ∈ ℤ̄`) as a complex of abelian groups: the subcomplex of Mathlib's
`HomComplex K L` with `Cochain`s in `extendedFiltration X Y q` and the restricted differential `δ`
(each `F^q Hom(K, L)` is stable under `δ`).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.3.
Catalogue: rt-con-rhom-bifiltered-derived-category. -/
noncomputable def filtrationComplex (q : ℤ∞) : CochainComplex AddCommGrpCat.{v} ℤ where
  X n := AddCommGrpCat.of (extendedFiltration X Y q n)
  d n m := AddCommGrpCat.ofHom (filtrationComplexD X Y q n m)
  shape n m hnm := AddCommGrpCat.ext fun z ↦ Subtype.ext (δ_shape n m hnm z.1)
  d_comp_d' n m l _ _ := AddCommGrpCat.ext fun z ↦ Subtype.ext (δ_δ n m l z.1)

/-- `q ↦ F^q Hom^n(K, L)` as an antitone map `ℤ̄ → AddSubgroup (Hom^n(K, L))`: `F^{q'} ⊂ F^q` for
`q ≤ q'` (a cochain mapping `F^m K` into `F^{m+q'} L` maps it into `F^{m+q} L ⊃ F^{m+q'} L`).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.3.
Catalogue: rt-con-rhom-bifiltered-derived-category. -/
def extendedFiltrationOrderHom (n : ℤ) :
    ℤ∞ →o (AddSubgroup (Cochain (X.obj (op ⊥)) (Y.obj (op ⊥)) n))ᵒᵈ where
  toFun q := OrderDual.toDual (extendedFiltration X Y q n)
  monotone' lo hi h := by
    refine OrderDual.toDual_le_toDual.2 ?_
    induction lo using WithBot.recBotCoe with
    | bot => exact le_top
    | coe lo =>
      induction hi using WithBot.recBotCoe with
      | bot => exact absurd h (by simp only [le_bot_iff, WithBot.coe_ne_bot, not_false_eq_true])
      | coe hi =>
        induction hi using WithTop.recTopCoe with
        | top => exact bot_le
        | coe hi =>
          induction lo using WithTop.recTopCoe with
          | top => exact absurd h (by
              simp only [WithBot.coe_top, top_le_iff, WithBot.coe_eq_top, WithTop.coe_ne_top,
                not_false_eq_true])
          | coe lo =>
            have h' : lo ≤ hi := by simpa only [WithBot.coe_le_coe, WithTop.coe_le_coe] using h
            intro z hz m p q hpq
            obtain ⟨g, hg⟩ := hz m p q hpq
            refine ⟨g ≫ (Y.map (homOfLE (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2
              (by omega)))).op).f q, Eq.trans ?_ hg⟩
            rw [Category.assoc, ← HomologicalComplex.comp_f, ← Functor.map_comp]
            rfl

/-- The filtered Hom complex `(Hom(K, L), F)` as a filtration diagram `ℤ̄ᵒᵖ ⥤ C(Ab)`: `q ↦ F^q`,
the subcomplex of Mathlib's `HomComplex K L` cut out by `filtration` (stable under `δ`), with
`F^{-∞} = HomComplex K L`, `F^{+∞} = 0` and the inclusions as transition maps (`F^q` decreases
in `q ∈ ℤ̄`).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.3.
Catalogue: rt-con-rhom-bifiltered-derived-category. -/
noncomputable def filteredHomComplex : ℤ∞ᵒᵖ ⥤ CochainComplex AddCommGrpCat.{v} ℤ where
  obj q := filtrationComplex X Y q.unop
  map h :=
    { f := fun n ↦ AddCommGrpCat.ofHom (AddSubgroup.inclusion (OrderDual.toDual_le_toDual.1
        ((extendedFiltrationOrderHom X Y n).monotone (leOfHom h.unop))))
      comm' := fun _ _ _ ↦ rfl }
  map_id _ := HomologicalComplex.hom_ext _ _ fun _ ↦ rfl
  map_comp _ _ := HomologicalComplex.hom_ext _ _ fun _ ↦ rfl

/-- A lower bound of the filtration of `Hom(K, L)`, `K`, `L` finitely filtered: an integer `k₀`
with `F^q Hom(K, L) = Hom(K, L)` for every `q ≤ k₀` in `ℤ̄` (`k₀ = a_L - b_K`, with `F^m L = L` for
`m ≤ a_L` and `F^m K = 0` for `m ≥ b_K`).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.3.
Catalogue: rt-con-rhom-bifiltered-derived-category. -/
noncomputable def filtrationLowerBound (X Y : Filtered C) :
    {k₀ : ℤ // ∀ r : ℤ∞, r ≤ ⌜k₀⌝ → ∀ n, extendedFiltration X.obj Y.obj r n = ⊤} :=
  ⟨Y.property.2.choose - X.property.2.choose_spec.choose, fun r hr n ↦ by
    induction r using WithBot.recBotCoe with
    | bot => rfl
    | coe r =>
      induction r using WithTop.recTopCoe with
      | top => exact absurd hr (by
          simp only [WithBot.coe_le_coe, top_le_iff, WithTop.coe_ne_top, not_false_eq_true])
      | coe k =>
        have hk : k ≤ Y.property.2.choose - X.property.2.choose_spec.choose := by
          simpa only [WithBot.coe_le_coe, WithTop.coe_le_coe] using hr
        refine eq_top_iff.2 fun z _ m p q hpq ↦ ?_
        by_cases hm : X.property.2.choose_spec.choose ≤ m
        · exact ⟨0, ((HomologicalComplex.eval C _ p).map_isZero
            (X.property.2.choose_spec.choose_spec.2 _
              (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 hm)))).eq_of_src _ _⟩
        · have hlift : ∀ j : ℤ, j ≤ Y.property.2.choose →
              ∀ {A : C} (f : A ⟶ (Y.obj.obj (op ⊥)).X q), ∃ g : A ⟶ (Y.obj.obj (op ⌜j⌝)).X q,
                g ≫ (Y.obj.map (homOfLE (bot_le : ⊥ ≤ ⌜j⌝)).op).f q = f := fun j hj A f ↦ by
            have := Y.property.2.choose_spec.choose_spec.1 ⌜j⌝
              (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 hj))
            exact ⟨f ≫ inv ((Y.obj.map (homOfLE (bot_le : ⊥ ≤ ⌜j⌝)).op).f q),
              by simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
          exact hlift _ (by omega) _⟩

/-- An upper bound of the filtration of `Hom(K, L)`, `K`, `L` finitely filtered: an integer `k₁`
with `F^q Hom(K, L) = 0` for every `q ≥ k₁` in `ℤ̄` (`k₁ = b_L - a_K`, with `F^m K = K` for
`m ≤ a_K` and `F^m L = 0` for `m ≥ b_L`).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.3.
Catalogue: rt-con-rhom-bifiltered-derived-category. -/
noncomputable def filtrationUpperBound (X Y : Filtered C) :
    {k₁ : ℤ // ∀ r : ℤ∞, ⌜k₁⌝ ≤ r → ∀ n, extendedFiltration X.obj Y.obj r n = ⊥} :=
  ⟨Y.property.2.choose_spec.choose - X.property.2.choose, fun r hr n ↦ by
    induction r using WithBot.recBotCoe with
    | bot => exact absurd hr (by simp only [le_bot_iff, WithBot.coe_ne_bot, not_false_eq_true])
    | coe r =>
      induction r using WithTop.recTopCoe with
      | top => rfl
      | coe k =>
        have hk : Y.property.2.choose_spec.choose - X.property.2.choose ≤ k := by
          simpa only [WithBot.coe_le_coe, WithTop.coe_le_coe] using hr
        refine eq_bot_iff.2 fun z hz ↦ (AddSubgroup.mem_bot).2 <| Cochain.ext _ _ fun p q hpq ↦ ?_
        obtain ⟨g, hg⟩ := hz X.property.2.choose p q hpq
        have := X.property.2.choose_spec.choose_spec.1 ⌜X.property.2.choose⌝ le_rfl
        obtain rfl : g = 0 := ((HomologicalComplex.eval C _ q).map_isZero
          (Y.property.2.choose_spec.choose_spec.2 _
            (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (by omega))))).eq_of_tgt g 0
        exact (cancel_epi ((X.obj.map (homOfLE (bot_le : ⊥ ≤ ⌜X.property.2.choose⌝)).op).f p)).1
          (hg.symm.trans (zero_comp.trans comp_zero.symm))⟩

/-- The filtered Hom complex `(Hom(K, L), F)` of finitely filtered complexes `K`, `L`, as an
object of `Filtered AddCommGrpCat`: with `a`, `b` the bounds of the filtrations, `F^k Hom = Hom`
for `k ≤ a_L - b_K` and `F^k Hom = 0` for `k ≥ b_L - a_K`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.3.
Catalogue: rt-con-rhom-bifiltered-derived-category. -/
noncomputable def filteredHomComplexFiltered (X Y : Filtered C) : Filtered AddCommGrpCat.{v} :=
  ⟨filteredHomComplex X.obj Y.obj, by
    refine ⟨fun i j h ↦ ?_, filtrationLowerBound X Y, filtrationUpperBound X Y, fun i hi ↦ ?_,
      fun i hi ↦ ?_⟩
    · refine HomologicalComplex.mono_of_mono_f _ fun n ↦ ?_
      exact ConcreteCategory.mono_of_injective _ fun z z' hzz ↦
        Subtype.ext (show z.1 = z'.1 from congrArg Subtype.val hzz)
    · have (n : ℤ) : IsIso (((filteredHomComplex X.obj Y.obj).map
          (homOfLE (bot_le : ⊥ ≤ i)).op).f n) :=
        ⟨AddCommGrpCat.ofHom (AddSubgroup.inclusion ((filtrationLowerBound X Y).2 i hi n).ge),
          rfl, rfl⟩
      exact HomologicalComplex.Hom.isIso_of_components _
    · refine (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun n ↦ ?_)
      have : Subsingleton (extendedFiltration X.obj Y.obj i n) := ⟨fun z z' ↦ Subtype.ext (by
        rw [(AddSubgroup.mem_bot).1 (((filtrationUpperBound X Y).2 i hi n).le z.2),
          (AddSubgroup.mem_bot).1 (((filtrationUpperBound X Y).2 i hi n).le z'.2)])⟩
      exact (@AddCommGrpCat.isZero_of_subsingleton
        (AddCommGrpCat.of (extendedFiltration X.obj Y.obj i n)) this).eq_of_src _ _⟩

end HomComplex

end CochainComplex
