import Canon.Lemmas.CategoryTheory.Monoidal.CouniversalMaps

/-!
# Couniversal arrows over equivalent spans

Let symmetric monoidal categories with pullback functors be given over the objects of a category.
Couniversal arrows from exterior products over a family of spans stay couniversal over equivalent
spans, and compatibility with automorphisms is kept.

## Main definitions and results

* `CategoryTheory.TensorPullback.bijective_pullExterior_of_isEquivalence`: the pullback of a
  couniversal arrow.
* `CategoryTheory.TensorPullback.SpanMaps`: maps of spans.
* `CategoryTheory.TensorPullback.CouniversalArrows.transport`: the arrows over equivalent spans.
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory.TensorPullback

open MonoidalCategory Functor.Monoidal

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}

section Exterior

variable {V V' A A' B B' : S} {t : V ⟶ A} {t' : V' ⟶ A'} {s : V ⟶ V'} {r : A ⟶ A'} {t₁ : V ⟶ B}
  {t₁' : V' ⟶ B'} {r₁ : B ⟶ B'} (ht : s ≫ t' = t ≫ r) (ht₁ : s ≫ t₁' = t₁ ≫ r₁) {a : 𝒜 A}
  {a' : 𝒜 A'} {b : 𝒜 B} {b' : 𝒜 B'} {z : 𝒜 V} {z' : 𝒜 V'} (f : a ⟶ (F.map r).obj a')
  (f₁ : b ⟶ (F.map r₁).obj b') (θ : (F.map t').obj a' ⊗ (F.map t₁').obj b' ⟶ z')
  (g : (F.map s).obj z' ⟶ z)

/-- **The pullback of a couniversal arrow** along an equivalence of spans is couniversal. -/
theorem bijective_pullExterior_of_isEquivalence [(F.map s).IsEquivalence]
    [(F.map r₁).IsEquivalence] [IsIso f] [IsIso f₁] [IsIso g]
    (H : ∀ N : 𝒜 B', Function.Bijective fun h : N ⟶ b' => _ ◁ (F.map t₁').map h ≫ θ) (N : 𝒜 B) :
    Function.Bijective fun h : N ⟶ b => _ ◁ (F.map t₁).map h ≫ pullExterior ht ht₁ f f₁ θ g := by
  let e := (F.map r₁).objObjPreimageIso N
  have h₁ : IsIso (squareArrow ht f) := by
    unfold squareArrow
    infer_instance
  have h₂ : IsIso (squareArrow ht₁ e.inv) := by
    unfold squareArrow
    infer_instance
  let i := (tensorIso (asIso (squareArrow ht f)) (asIso (squareArrow ht₁ e.inv))) ≪≫
    μIso (F.map s) _ _
  have h := (i.homFromEquiv (Z := z)).symm.bijective.comp ((asIso g).homToEquiv.bijective.comp
    (((Functor.FullyFaithful.ofFullyFaithful (F.map s)).homEquiv).bijective.comp (H _)))
  refine (Function.Bijective.of_comp_iff _ (((Functor.FullyFaithful.ofFullyFaithful
    (F.map r₁)).homEquiv.trans e.homFromEquiv).trans (asIso f₁).symm.homToEquiv).bijective).1 ?_
  refine Eq.mp (congrArg Function.Bijective (funext fun h => Eq.symm ?_)) h
  refine (whiskerLeft_comp_pullExterior ht ht₁ f f₁ θ g _).trans ((congrArg
    (pullExterior ht ht₁ f · θ g) ?_).trans ((pullExterior_whiskerLeft_comp ht ht₁ f θ g e.inv
      h).symm.trans ?_))
  · simp [Functor.FullyFaithful.homEquiv]
  · simp [i, pullExterior]

end Exterior

/-- The pullback of a couniversal arrow between objects from one base along an equivalence of
spans. -/
theorem bijective_pullFrom {U O A B V Y Z V₀ : S} {o : U ⟶ O} {t : V ⟶ A} {t₁ : V ⟶ B} {b : B ⟶ U}
    {m : V ⟶ U} {b₀ : B ⟶ O} {m₀ : V ⟶ O} {p : V₀ ⟶ Y} {p₁ : V₀ ⟶ Z} {z : Z ⟶ O} {v : V₀ ⟶ O}
    {q : V ⟶ V₀} {q₀ : A ⟶ Y} {q₁ : B ⟶ Z} {c : 𝒜 A} {c₀ : 𝒜 Y} {M₁ M₂ : 𝒜 O} {e₁ e₂ : 𝒜 U}
    (hq : q ≫ p = t ≫ q₀) (hq₁ : q ≫ p₁ = t₁ ≫ q₁) (hb : b ≫ o = b₀) (hz : q₁ ≫ z = b₀)
    (hv : q ≫ v = m₀) (hm : m ≫ o = m₀) (κ : c ⟶ (F.map q₀).obj c₀) (a₁ : e₁ ⟶ (F.map o).obj M₁)
    (a₂ : (F.map o).obj M₂ ⟶ e₂)
    (θ : (F.map p).obj c₀ ⊗ (F.map p₁).obj ((F.map z).obj M₁) ⟶ (F.map v).obj M₂)
    [(F.map q).IsEquivalence] [(F.map q₁).IsEquivalence] [IsIso κ] [IsIso a₁] [IsIso a₂]
    (H : ∀ N : 𝒜 Z, Function.Bijective fun h : N ⟶ (F.map z).obj M₁ => _ ◁ (F.map p₁).map h ≫ θ)
    (N : 𝒜 B) : Function.Bijective fun h : N ⟶ (F.map b).obj e₁ =>
      _ ◁ (F.map t₁).map h ≫ pullFrom hq hq₁ hb hz hv hm κ a₁ a₂ θ :=
  bijective_pullExterior_of_isEquivalence hq hq₁ κ _ θ _ H N

section Spans

variable {κ κ' : Type*} {O Y U A : S} {Z V : κ → S} (p : ∀ j, V j ⟶ Y) (p₁ : ∀ j, V j ⟶ Z j)
  (z : ∀ j, Z j ⟶ O) (v : ∀ j, V j ⟶ O) {B V' : κ' → S} (t : ∀ j, V' j ⟶ A) (t₁ : ∀ j, V' j ⟶ B j)
  (b : ∀ j, B j ⟶ U) (m : ∀ j, V' j ⟶ U) (o : U ⟶ O) (q₀ : A ⟶ Y)

/-- Maps from spans over `U` to spans over `O`. -/
structure SpanMaps where
  /-- The index of the image. -/
  index : κ' → κ
  /-- The maps of the second ends. -/
  second (j : κ') : B j ⟶ Z (index j)
  /-- The maps of the spans. -/
  map (j : κ') : V' j ⟶ V (index j)
  map_comp_first (j : κ') : map j ≫ p (index j) = t j ≫ q₀
  map_comp_second (j : κ') : map j ≫ p₁ (index j) = t₁ j ≫ second j
  base_second (j : κ') : b j ≫ o = second j ≫ z (index j)
  base_map (j : κ') : m j ≫ o = map j ≫ v (index j)

end Spans

namespace CouniversalArrows

variable {κ κ' C : Type*} [Category* C] {O Y U A : S} {Z V : κ → S} {p : ∀ j, V j ⟶ Y}
  {p₁ : ∀ j, V j ⟶ Z j} {z : ∀ j, Z j ⟶ O} {v : ∀ j, V j ⟶ O} {M : C ⥤ 𝒜 O} {c c' : 𝒜 Y}
  {R R' : C ⥤ C} {B V' : κ' → S} {t : ∀ j, V' j ⟶ A} {t₁ : ∀ j, V' j ⟶ B j} {b : ∀ j, B j ⟶ U}
  {m : ∀ j, V' j ⟶ U} {o : U ⟶ O} {q₀ : A ⟶ Y} (φ : SpanMaps p p₁ z v t t₁ b m o q₀)

/-- The arrows over some of the spans. -/
def restrict (θ : CouniversalArrows F p p₁ z v M c R) (l : κ' → κ) :
    CouniversalArrows F (fun j => p (l j)) (fun j => p₁ (l j)) (fun j => z (l j)) (fun j => v (l j))
      M c R where
  arrow j := θ.arrow (l j)
  bijective j := θ.bijective (l j)
  natural j := θ.natural (l j)

variable [∀ j, (F.map (φ.map j)).IsEquivalence] [∀ j, (F.map (φ.second j)).IsEquivalence]

/-- Couniversal arrows over equivalent spans. -/
def transport (θ : CouniversalArrows F p p₁ z v M c R) :
    CouniversalArrows F t t₁ b m (M ⋙ F.map o) ((F.map q₀).obj c) R :=
  (θ.restrict φ.index).pull (F := F) (G := 𝟭 S) (Iso.refl _) φ.map_comp_first φ.map_comp_second
    φ.base_second φ.base_map (𝟙 ((F.map q₀).obj c)) fun j X =>
      bijective_pullFrom (F := F) (φ.map_comp_first j) (φ.map_comp_second j) (φ.base_second j) rfl
        rfl (φ.base_map j) (𝟙 _) (𝟙 _) (𝟙 _) _ (θ.bijective (φ.index j) X)

variable {φ} {θ : CouniversalArrows F p p₁ z v M c R} {θ' : CouniversalArrows F p p₁ z v M c' R'}

theorem IsNaturalAlong.transport {j : κ'} {r : Z (φ.index j) ⟶ Z (φ.index j)}
    {s : V (φ.index j) ⟶ V (φ.index j)} {hs : s ≫ p (φ.index j) = p (φ.index j) ≫ 𝟙 Y}
    {hs₁ : s ≫ p₁ (φ.index j) = p₁ (φ.index j) ≫ r} {hr : r ≫ z (φ.index j) = z (φ.index j)}
    {hv : s ≫ v (φ.index j) = v (φ.index j)} (H : θ.IsNaturalAlong hs hs₁ hr hv) {r' : B j ⟶ B j}
    {s' : V' j ⟶ V' j} (ht : s' ≫ t j = t j ≫ 𝟙 A) (ht₁ : s' ≫ t₁ j = t₁ j ≫ r')
    (hb : r' ≫ b j = b j) (hm : s' ≫ m j = m j) (e : φ.second j ≫ r = r' ≫ φ.second j)
    (e' : φ.map j ≫ s = s' ≫ φ.map j) : (transport φ θ).IsNaturalAlong ht ht₁ hb hm :=
  IsNaturalAlong.pull (F := F) (G := 𝟭 S) (θ.restrict φ.index) (hs := hs) (hs₁ := hs₁) (hr := hr)
    (hv' := hv) H ht ht₁ hb hm e e'

theorem IsCompatible.transport {r : Y ⟶ Y} {f : c ⟶ (F.map r).obj c'} {s : ∀ j, V j ⟶ V j}
    {hs : ∀ j, s j ≫ p j = p j ≫ r} {hs₁ : ∀ j, s j ≫ p₁ j = p₁ j ≫ 𝟙 (Z j)}
    {hv : ∀ j, s j ≫ v j = v j} {X : C} {ρ : R'.obj X ⟶ R.obj X}
    (H : θ.IsCompatible θ' f hs hs₁ hv ρ) {r' : A ⟶ A}
    {f' : (F.map q₀).obj c ⟶ (F.map r').obj ((F.map q₀).obj c')} {s' : ∀ j, V' j ⟶ V' j}
    (ht : ∀ j, s' j ≫ t j = t j ≫ r') (ht₁ : ∀ j, s' j ≫ t₁ j = t₁ j ≫ 𝟙 (B j))
    (hm : ∀ j, s' j ≫ m j = m j) {w : A ⟶ Y} (hw : q₀ ≫ r = w) (hw' : r' ≫ q₀ = w)
    (e : ∀ j, φ.map j ≫ s (φ.index j) = s' j ≫ φ.map j)
    (hf : f' ≫ (F.comp hw').hom.app c' = (F.map q₀).map f ≫ (F.comp hw).hom.app c') :
    (transport φ θ).IsCompatible (transport φ θ') f' ht ht₁ hm ρ :=
  IsCompatible.pull (F := F) (G := 𝟭 S) (hs := fun j => hs (φ.index j))
    (hs₁ := fun j => hs₁ (φ.index j)) (hv' := fun j => hv (φ.index j)) (θ.restrict φ.index)
    (θ' := θ'.restrict φ.index) (fun j => H (φ.index j)) ht ht₁ hm hw hw' e
    (((congrArg (f' ≫ ·) ((congrArg (· ≫ _) ((F.map r').map_id _)).trans
      (Category.id_comp _))).trans hf).trans (Category.id_comp _).symm)

variable (φ) in
/-- Maps over the equivalent spans come from maps over the given ones, and compatibility does. -/
theorem exists_isCompatible_transport [(F.map q₀).Full] {r : Y ⟶ Y} {s : ∀ j, V j ⟶ V j}
    (hs : ∀ j, s j ≫ p j = p j ≫ r) (hs₁ : ∀ j, s j ≫ p₁ j = p₁ j ≫ 𝟙 (Z j))
    (hv : ∀ j, s j ≫ v j = v j) {r' : A ⟶ A}
    (f' : (F.map q₀).obj c ⟶ (F.map r').obj ((F.map q₀).obj c')) {s' : ∀ j, V' j ⟶ V' j}
    (ht : ∀ j, s' j ≫ t j = t j ≫ r') (ht₁ : ∀ j, s' j ≫ t₁ j = t₁ j ≫ 𝟙 (B j))
    (hm : ∀ j, s' j ≫ m j = m j) (h : r' ≫ q₀ = q₀ ≫ r)
    (e : ∀ j, φ.map j ≫ s (φ.index j) = s' j ≫ φ.map j) : ∃ f : c ⟶ (F.map r).obj c',
      ∀ {M : C ⥤ 𝒜 O} {R R' : C ⥤ C} (θ : CouniversalArrows F p p₁ z v M c R)
        (θ' : CouniversalArrows F p p₁ z v M c' R') {X : C} (ρ : R'.obj X ⟶ R.obj X),
        θ.IsCompatible θ' f hs hs₁ hv ρ →
          (transport φ θ).IsCompatible (transport φ θ') f' ht ht₁ hm ρ :=
  ⟨(F.map q₀).preimage (f' ≫ (F.comp h).hom.app c' ≫ (F.comp rfl).inv.app c'),
    fun _ _ _ _ H => H.transport ht ht₁ hm rfl h e (by simp)⟩

theorem IsMap.transport {f : c ⟶ c'} {X : C} {ρ : R'.obj X ⟶ R.obj X} (H : θ.IsMap θ' f ρ) :
    (transport φ θ).IsMap (transport φ θ') ((F.map q₀).map f) ρ :=
  IsMap.pull (F := F) (G := 𝟭 S) (θ := θ.restrict φ.index) (θ' := θ'.restrict φ.index)
    (fun j => H (φ.index j)) ((Category.comp_id _).trans (Category.id_comp _).symm)

end CouniversalArrows

end CategoryTheory.TensorPullback

end
