/-
Transposition along an adjunction in a bicategory that the compositions are read in.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Transpose
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Witness
import Canon.Lemmas.HigherFusion.GappedBoundary.WhiskeredTriangles
import Mathlib.CategoryTheory.Bicategory.Opposites

/-!
# Compositions read in a bicategory

A frame of a composition of spaces reads its arrows as 2-morphisms of a bicategory, its pairs as
composites of 1-morphisms and its composites of arrows as horizontal composites. Opposite
compositions are read in the opposite bicategory. If compositions with associativity are read so
and a 1-morphism read from the first space is left adjoint to one read from the second, then
transposition is an equivalence.

* `HigherFusion.CompSpan.Frame`, `Frame.ofNatural`, `Frame.swap`: frames and their opposites.
* `HigherFusion.CompSpan.Assoc.IsFramed`, `IsFramed.swap`: associativity read as the associator.
* `HigherFusion.CompSpan.Frame.ofWitness`, `Assoc.isFramed_of_witness`: frames by named images,
  at an index that the spaces of arrows have syntactically.
* `HigherFusion.isEquivalence_transposeArrow_of_frames`: the equivalence.
-/

universe v w₁ v₁ u₁

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open _root_.Bicategory.Opposite (opFunctor op2)
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {n : ℕ} {A B D E U AB BE : NUpleSimplicialSpace.{v} (n + 2)} {K : Type u₁}
  [Bicategory.{w₁, v₁} K] {a b c d : K}

namespace CompSpan

/-- A composition read in a bicategory. -/
structure Frame (s : CompSpan A B D) (FA : hoCat A ⥤ (a ⟶ b)) (FB : hoCat B ⥤ (b ⟶ c))
    (FD : hoCat D ⥤ (a ⟶ c)) where
  /-- The composite of a pair is that of its 1-morphisms. -/
  iso : ∀ {x : A.Obj} {y : B.Obj} {z : D.Obj}, s.Point x y z →
    (FD.obj (hoCat.mk z) ≅ FA.obj (hoCat.mk x) ≫ FB.obj (hoCat.mk y))
  map_comp : ∀ {x x' : A.Obj} {y y' : B.Obj} {z z' : D.Obj} (τ : s.Point x y z)
    (τ' : s.Point x' y' z') (k : hoCat (A.homSpace x x')) (l : hoCat (B.homSpace y y')),
    FD.map (hoCat.homMk ((s.comp τ τ').obj (k, l)).as) =
      (iso τ).hom ≫ (FA.map (hoCat.homMk k.as) ▷ FB.obj (hoCat.mk y) ≫
        FA.obj (hoCat.mk x') ◁ FB.map (hoCat.homMk l.as)) ≫ (iso τ').inv

variable {s : CompSpan A B D} {FA : hoCat A ⥤ (a ⟶ b)} {FB : hoCat B ⥤ (b ⟶ c)}
  {FD : hoCat D ⥤ (a ⟶ c)}

/-- A frame from comparisons at the pairs that are natural in the arrows between pairs. -/
def Frame.ofNatural
    (iso : ∀ {x : A.Obj} {y : B.Obj} {z : D.Obj}, s.Point x y z →
      (FD.obj (hoCat.mk z) ≅ FA.obj (hoCat.mk x) ≫ FB.obj (hoCat.mk y)))
    (h : ∀ {x x' : A.Obj} {y y' : B.Obj} {z z' : D.Obj} (τ : s.Point x y z) (τ' : s.Point x' y' z')
      (u : (s.apex.homSpace τ.pt τ'.pt).Obj),
      FD.map (hoCat.homMk (objMap (homSpaceMapOfEq s.third τ.third_eq τ'.third_eq) u)) ≫
          (iso τ').hom =
        (iso τ).hom ≫
          FA.map (hoCat.homMk (objMap (homSpaceMapOfEq s.first τ.fst_eq τ'.fst_eq) u)) ▷
              FB.obj (hoCat.mk y) ≫
            FA.obj (hoCat.mk x') ◁
              FB.map (hoCat.homMk (objMap (homSpaceMapOfEq s.second τ.snd_eq τ'.snd_eq) u))) :
    s.Frame FA FB FD where
  iso := iso
  map_comp τ τ' k l := by
    obtain ⟨u, hu, hu', e⟩ := exists_witness_arrowComp s.isPairSpan τ τ' k l
    rw [← Category.assoc, Iso.eq_comp_inv, ← e, ← hu, ← hu']
    exact h τ τ' u

/-- A composable pair of the opposite composition, in the original order. -/
def Point.unswap {x : A.Obj} {y : B.Obj} {z : D.Obj} (τ : s.swap.Point y x z) : s.Point x y z :=
  ⟨τ.pt, τ.snd_eq, τ.fst_eq, τ.third_eq⟩

/-- The opposite composition, read in the opposite bicategory. -/
def Frame.swap (F : s.Frame FA FB FD) (hD : IsCompleteNFoldSegal D) :
    s.swap.Frame (FB ⋙ opFunctor b c) (FA ⋙ opFunctor a b) (FD ⋙ opFunctor a c) where
  iso τ := (opFunctor a c).mapIso (F.iso τ.unswap)
  map_comp {y y' x x' z z'} τ τ' l k := by
    obtain ⟨I⟩ := nonempty_comp_swap s τ.unswap τ'.unswap
    have e : hoCat.homMk ((s.swap.comp τ τ').obj (l, k)).as =
        hoCat.homMk ((s.comp τ.unswap τ'.unswap).obj (k, l)).as :=
      homMk_eq_of_iso hD (I.app (l, k))
    change op2 (FD.map (hoCat.homMk ((s.swap.comp τ τ').obj (l, k)).as)) = _
    rw [e, F.map_comp, ← Bicategory.whisker_exchange]
    rfl

/-- Associativity of compositions read as the associator. -/
def Assoc.IsFramed {s₃ : CompSpan A B AB} {s₂ : CompSpan A BE D} {s₁ : CompSpan AB E D}
    {s₀ : CompSpan B E BE} (T : Assoc s₃ s₂ s₁ s₀) {FA : hoCat A ⥤ (a ⟶ b)}
    {FB : hoCat B ⥤ (b ⟶ c)} {FE : hoCat E ⥤ (c ⟶ d)} {FAB : hoCat AB ⥤ (a ⟶ c)}
    {FBE : hoCat BE ⥤ (b ⟶ d)} {FD : hoCat D ⥤ (a ⟶ d)} (F₃ : s₃.Frame FA FB FAB)
    (F₂ : s₂.Frame FA FBE FD) (F₁ : s₁.Frame FAB FE FD) (F₀ : s₀.Frame FB FE FBE) : Prop :=
  ∀ (t : T.apex.Obj) {x : A.Obj} {y : B.Obj} {z : E.Obj} {p : AB.Obj} {r : BE.Obj} {o : D.Obj}
    (τ₃ : s₃.Point x y p) (τ₂ : s₂.Point x r o) (τ₁ : s₁.Point p z o) (τ₀ : s₀.Point y z r),
    objMap T.face₃ t = τ₃.pt → objMap T.face₂ t = τ₂.pt → objMap T.face₁ t = τ₁.pt →
    objMap T.face₀ t = τ₀.pt →
    (F₁.iso τ₁).hom ≫ (F₃.iso τ₃).hom ▷ FE.obj (hoCat.mk z) ≫
        (α_ (FA.obj (hoCat.mk x)) (FB.obj (hoCat.mk y)) (FE.obj (hoCat.mk z))).hom =
      (F₂.iso τ₂).hom ≫ FA.obj (hoCat.mk x) ◁ (F₀.iso τ₀).hom

/-- Opposite associativity is read as the associator of the opposite bicategory. -/
theorem Assoc.IsFramed.swap {s₃ : CompSpan A B AB} {s₂ : CompSpan A BE D} {s₁ : CompSpan AB E D}
    {s₀ : CompSpan B E BE} {T : Assoc s₃ s₂ s₁ s₀} {FA : hoCat A ⥤ (a ⟶ b)}
    {FB : hoCat B ⥤ (b ⟶ c)} {FE : hoCat E ⥤ (c ⟶ d)} {FAB : hoCat AB ⥤ (a ⟶ c)}
    {FBE : hoCat BE ⥤ (b ⟶ d)} {FD : hoCat D ⥤ (a ⟶ d)} {F₃ : s₃.Frame FA FB FAB}
    {F₂ : s₂.Frame FA FBE FD} {F₁ : s₁.Frame FAB FE FD} {F₀ : s₀.Frame FB FE FBE}
    (h : T.IsFramed F₃ F₂ F₁ F₀) (hAB : IsCompleteNFoldSegal AB) (hBE : IsCompleteNFoldSegal BE)
    (hD : IsCompleteNFoldSegal D) :
    T.swap.IsFramed (F₀.swap hBE) (F₁.swap hD) (F₂.swap hD) (F₃.swap hAB) := by
  intro t z y x r p o τ₃ τ₂ τ₁ τ₀ k₃ k₂ k₁ k₀
  have e := h t τ₀.unswap τ₁.unswap τ₂.unswap τ₃.unswap k₀ k₁ k₂ k₃
  refine congrArg op2 (?_ : (F₂.iso τ₁.unswap).hom ≫ FA.obj (hoCat.mk x) ◁ (F₀.iso τ₃.unswap).hom ≫
      (α_ (FA.obj (hoCat.mk x)) (FB.obj (hoCat.mk y)) (FE.obj (hoCat.mk z))).inv =
    (F₁.iso τ₂.unswap).hom ≫ (F₃.iso τ₀.unswap).hom ▷ FE.obj (hoCat.mk z))
  rw [← reassoc_of% e, Iso.hom_inv_id, Category.comp_id]

section Witness

-- The index of the spaces is written as the spaces of arrows between the objects of an
-- `(n + 1 + 2)`-fold space have it, so that instances at these are found syntactically.
variable {n : ℕ} {P A B D : NUpleSimplicialSpace.{v} (n + 1 + 1)} {α : P ⟶ A} {β : P ⟶ B}
  {γ : P ⟶ D} {FA : hoCat A ⥤ (a ⟶ b)} {FB : hoCat B ⥤ (b ⟶ c)} {FD : hoCat D ⥤ (a ⟶ c)}

/-- A frame from comparisons at the elements of the apex with named images, natural in arrows. -/
def Frame.ofWitness (h : IsPairSpan α β)
    (iso : ∀ {t : P.Obj} {x : A.Obj} {y : B.Obj} {z : D.Obj}, objMap α t = x → objMap β t = y →
      objMap γ t = z → (FD.obj (hoCat.mk z) ≅ FA.obj (hoCat.mk x) ≫ FB.obj (hoCat.mk y)))
    (nat : ∀ {t t' : P.Obj} {x x' : A.Obj} {y y' : B.Obj} {z z' : D.Obj} (ha : objMap α t = x)
      (hb : objMap β t = y) (hd : objMap γ t = z) (ha' : objMap α t' = x') (hb' : objMap β t' = y')
      (hd' : objMap γ t' = z') (u : (P.homSpace t t').Obj),
      FD.map (hoCat.homMk (objMap (homSpaceMapOfEq γ hd hd') u)) ≫ (iso ha' hb' hd').hom =
        (iso ha hb hd).hom ≫
          FA.map (hoCat.homMk (objMap (homSpaceMapOfEq α ha ha') u)) ▷ FB.obj (hoCat.mk y) ≫
            FA.obj (hoCat.mk x') ◁ FB.map (hoCat.homMk (objMap (homSpaceMapOfEq β hb hb') u))) :
    (CompSpan.mk P α β γ h).Frame FA FB FD :=
  .ofNatural (fun τ => iso τ.fst_eq τ.snd_eq τ.third_eq)
    fun τ τ' u => nat τ.fst_eq τ.snd_eq τ.third_eq τ'.fst_eq τ'.snd_eq τ'.third_eq u

variable {T P₃ P₂ P₁ P₀ E AB BE : NUpleSimplicialSpace.{v} (n + 1 + 1)} {FE : hoCat E ⥤ (c ⟶ d)}
  {FAB : hoCat AB ⥤ (a ⟶ c)} {FBE : hoCat BE ⥤ (b ⟶ d)} {GD : hoCat D ⥤ (a ⟶ d)}
  {a₃ : P₃ ⟶ A} {b₃ : P₃ ⟶ B} {d₃ : P₃ ⟶ AB} {h₃ : IsPairSpan a₃ b₃}
  {a₂ : P₂ ⟶ A} {b₂ : P₂ ⟶ BE} {d₂ : P₂ ⟶ D} {h₂ : IsPairSpan a₂ b₂}
  {a₁ : P₁ ⟶ AB} {b₁ : P₁ ⟶ E} {d₁ : P₁ ⟶ D} {h₁ : IsPairSpan a₁ b₁}
  {a₀ : P₀ ⟶ B} {b₀ : P₀ ⟶ E} {d₀ : P₀ ⟶ BE} {h₀ : IsPairSpan a₀ b₀}
  {f₃ : T ⟶ P₃} {f₂ : T ⟶ P₂} {f₁ : T ⟶ P₁} {f₀ : T ⟶ P₀}
  {hp : IsPairSpan (f₃ ≫ a₃) f₀} {e₁ : f₃ ≫ a₃ = f₂ ≫ a₂} {e₂ : f₀ ≫ d₀ = f₂ ≫ b₂}
  {e₃ : f₀ ≫ a₀ = f₃ ≫ b₃} {e₄ : f₃ ≫ d₃ = f₁ ≫ a₁} {e₅ : f₀ ≫ b₀ = f₁ ≫ b₁}
  {e₆ : f₁ ≫ d₁ = f₂ ≫ d₂}

/-- Frames by named images read an associativity as the associator when the comparisons at the
faces of each triple differ by it. -/
theorem Assoc.isFramed_of_witness (F₃ : (CompSpan.mk P₃ a₃ b₃ d₃ h₃).Frame FA FB FAB)
    (F₂ : (CompSpan.mk P₂ a₂ b₂ d₂ h₂).Frame FA FBE GD)
    (F₁ : (CompSpan.mk P₁ a₁ b₁ d₁ h₁).Frame FAB FE GD)
    (F₀ : (CompSpan.mk P₀ a₀ b₀ d₀ h₀).Frame FB FE FBE)
    (h : ∀ (t : T.Obj) {x : A.Obj} {y : B.Obj} {z : E.Obj} {p : AB.Obj} {r : BE.Obj} {o : D.Obj}
      (u₁ : objMap a₃ (objMap f₃ t) = x) (u₂ : objMap b₃ (objMap f₃ t) = y)
      (u₃ : objMap d₃ (objMap f₃ t) = p) (u₄ : objMap a₂ (objMap f₂ t) = x)
      (u₅ : objMap b₂ (objMap f₂ t) = r) (u₆ : objMap d₂ (objMap f₂ t) = o)
      (u₇ : objMap a₁ (objMap f₁ t) = p) (u₈ : objMap b₁ (objMap f₁ t) = z)
      (u₉ : objMap d₁ (objMap f₁ t) = o) (v₁ : objMap a₀ (objMap f₀ t) = y)
      (v₂ : objMap b₀ (objMap f₀ t) = z) (v₃ : objMap d₀ (objMap f₀ t) = r),
      (F₁.iso ⟨objMap f₁ t, u₇, u₈, u₉⟩).hom ≫
          (F₃.iso ⟨objMap f₃ t, u₁, u₂, u₃⟩).hom ▷ FE.obj (hoCat.mk z) ≫
            (α_ (FA.obj (hoCat.mk x)) (FB.obj (hoCat.mk y)) (FE.obj (hoCat.mk z))).hom =
        (F₂.iso ⟨objMap f₂ t, u₄, u₅, u₆⟩).hom ≫
          FA.obj (hoCat.mk x) ◁ (F₀.iso ⟨objMap f₀ t, v₁, v₂, v₃⟩).hom) :
    (Assoc.mk T f₃ f₂ f₁ f₀ hp e₁ e₂ e₃ e₄ e₅ e₆).IsFramed F₃ F₂ F₁ F₀ := by
  intro t x y z p r o τ₃ τ₂ τ₁ τ₀ k₃ k₂ k₁ k₀
  obtain ⟨_, u₁, u₂, u₃⟩ := τ₃
  obtain ⟨_, u₄, u₅, u₆⟩ := τ₂
  obtain ⟨_, u₇, u₈, u₉⟩ := τ₁
  obtain ⟨_, v₁, v₂, v₃⟩ := τ₀
  subst k₃ k₂ k₁ k₀
  exact h t u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ v₁ v₂ v₃

end Witness

end CompSpan

/-- A class of arrows with any given reading, when the reading is full. -/
theorem exists_map_homMk_eq (F : hoCat A ⥤ (a ⟶ b)) [F.Full] (hA : IsNFoldSegal A) {x y : A.Obj}
    (φ : F.obj (hoCat.mk x) ⟶ F.obj (hoCat.mk y)) :
    ∃ k : hoCat (A.homSpace x y), F.map (hoCat.homMk k.as) = φ := by
  obtain ⟨ψ, rfl⟩ := F.map_surjective φ
  obtain ⟨k, rfl⟩ := hoCat.exists_homMk_eq hA.isSegalSpace_zeroSlice ψ
  exact ⟨hoCat.mk k, rfl⟩

section Transposition

variable {A₁ D₁ : NUpleSimplicialSpace.{v} (n + 2)} {mq : CompSpan A₁ B U} {mp : CompSpan B A D}
  {mc : CompSpan B A₁ D₁} {la : CompSpan U A A} {ra : CompSpan A₁ D A} {dd : CompSpan D₁ D D}
  (hA : IsCompleteNFoldSegal A) (hD : IsCompleteNFoldSegal D)
  {FA₁ : hoCat A₁ ⥤ (a ⟶ b)} {FB : hoCat B ⥤ (b ⟶ a)} {FU : hoCat U ⥤ (a ⟶ a)}
  {FA : hoCat A ⥤ (a ⟶ c)} {FD : hoCat D ⥤ (b ⟶ c)} {FD₁ : hoCat D₁ ⥤ (b ⟶ b)}
  {f₁ fx : A₁.Obj} {f₂ r v : A.Obj} {g : B.Obj} {q : U.Obj} {p o : D.Obj}

include hD in
/-- **Transposition along an adjunction is an equivalence**, for compositions read in a
bicategory. -/
theorem isEquivalence_transposeArrow_of_frames [FA.Full] [FA.Faithful] [FD.Full] [FD.Faithful]
    [FD₁.Full] (Fq : mq.Frame FA₁ FB FU) (Fp : mp.Frame FB FA FD) (Fc : mc.Frame FB FA₁ FD₁)
    (Fl : la.Frame FU FA FA) (Fr : ra.Frame FA₁ FD FA) (Fd : dd.Frame FD₁ FD FD)
    (T : CompSpan.Assoc mq ra la mp) (hT : T.IsFramed Fq Fr Fl Fp)
    (S : CompSpan.Assoc mc mp dd ra) (hS : S.IsFramed Fc Fp Fd Fr)
    {oU : A.Obj → U.Obj} (σ : ∀ x, la.Point (oU x) x x)
    (hσ : ∀ x x', ∃ e : hoCat (U.homSpace (oU x) (oU x')), IsIso (hoCat.homMk e.as) ∧
      Nonempty (la.whiskerFst (σ x) (σ x') e ≅ 𝟭 _))
    {oD : D.Obj → D₁.Obj} (δ : ∀ z, dd.Point (oD z) z z)
    (hδ : ∀ z z', ∃ e : hoCat (D₁.homSpace (oD z) (oD z')), IsIso (hoCat.homMk e.as) ∧
      Nonempty (dd.whiskerFst (δ z) (δ z') e ≅ 𝟭 _))
    (iD : ∀ z, Nonempty (FD₁.obj (hoCat.mk (oD z)) ≅ 𝟙 b))
    (t : T.apex.Obj) (τ₃ : mq.Point f₁ g q) (τ₂ : ra.Point f₁ p r) (τ₁ : la.Point q f₂ r)
    (τ₀ : mp.Point g f₂ p) (k₃ : objMap T.face₃ t = τ₃.pt) (k₂ : objMap T.face₂ t = τ₂.pt)
    (k₁ : objMap T.face₁ t = τ₁.pt) (k₀ : objMap T.face₀ t = τ₀.pt) (σx : ra.Point fx o v)
    (adj : Bicategory.Adjunction (FA₁.obj (hoCat.mk f₁)) (FB.obj (hoCat.mk g)))
    (η : hoCat (U.homSpace (oU f₂) q)) (i : FU.obj (hoCat.mk (oU f₂)) ≅ 𝟙 a)
    (hη : FU.map (hoCat.homMk η.as) = i.hom ≫ adj.unit ≫ (Fq.iso τ₃).inv)
    (c : hoCat (A₁.homSpace f₁ fx)) [IsIso (hoCat.homMk c.as)] :
    (transposeArrow hA (σ f₂) τ₁ τ₂ σx η c).IsEquivalence := by
  have hidA : ∀ x, FA.map (hoCat.homMk (hoCat.mk (A.idHom x)).as) = 𝟙 _ := fun x =>
    (congrArg FA.map (hoCat.homMk_idHom x)).trans (FA.map_id _)
  have hidD : ∀ x, FD.map (hoCat.homMk (hoCat.mk (D.idHom x)).as) = 𝟙 _ := fun x =>
    (congrArg FD.map (hoCat.homMk_idHom x)).trans (FD.map_id _)
  refine isEquivalence_transposeArrow (mq := mq) (mp := mp) (mc := mc) (dd := dd) hA hD T t
      τ₃ τ₂ τ₁ τ₀ k₃
    k₂ k₁ k₀ σ hσ σx η c S δ hδ ?_ ?_
  · intro t' f₁' w' r' g' q' p' τ₃' τ₂' τ₁' τ₀' l₃ l₂ l₁ l₀ k k' l ω e μ _ hkk hl hω he hμ
    have hk : FA₁.map (hoCat.homMk k.as) ≫ FA₁.map (hoCat.homMk k'.as) =
        FA₁.map (hoCat.homMk c.as) := by
      rw [← Functor.map_comp, hkk]
    have hμ' := congrArg FU.map hμ
    rw [Functor.map_comp, Functor.map_comp, Fq.map_comp τ₃ τ₃'] at hμ'
    obtain ⟨e₀', he₀⟩ := exists_isIso_transpose adj (Fl.iso (σ w')) (Fl.iso τ₁') (Fr.iso τ₂')
      (Fq.iso τ₃) (Fq.iso τ₃') (Fp.iso τ₀') (Fr.iso σx) (hT t' τ₃' τ₂' τ₁' τ₀' l₃ l₂ l₁ l₀) i hη
      (FU.map (hoCat.homMk e.as)) (FA₁.map (hoCat.homMk k.as)) (FA₁.map (hoCat.homMk k'.as)) hk
      (FB.map (hoCat.homMk l.as)) hμ' (FA.map (hoCat.homMk ω.as))
    obtain ⟨e₀, rfl⟩ := exists_map_homMk_eq FD hD.1 e₀'
    refine ⟨e₀, ?_⟩
    refine @isIso_of_reflects_iso _ _ _ _ _ _ _ FA ?_ _
    simp only [homMk_compFunctor_obj, Functor.map_comp, Fl.map_comp, Fr.map_comp, hidA,
      Bicategory.whiskerLeft_id, Category.comp_id]
    exact he₀
  · intro s f' r' g' p' m m₁ ζ₃ ζ₂ ζ₁ ζ₀ l₃ l₂ l₁ l₀ κ α β hκ hα hβ
    obtain ⟨j⟩ := iD p'
    obtain ⟨ε', hε⟩ := exists_isIso_transposeBack adj (Fl.iso (σ f₂)) (Fl.iso τ₁) (Fr.iso τ₂)
      (Fq.iso τ₃) (Fp.iso τ₀) (hT t τ₃ τ₂ τ₁ τ₀ k₃ k₂ k₁ k₀) (Fp.iso ζ₂) (Fd.iso ζ₁) (Fr.iso ζ₀)
      (Fc.iso ζ₃) (hS s ζ₃ ζ₂ ζ₁ ζ₀ l₃ l₂ l₁ l₀) (Fd.iso (δ p')) i j hη
      (FB.map (hoCat.homMk κ.as)) (FA₁.map (hoCat.homMk α.as)) (FD.map (hoCat.homMk β.as))
    obtain ⟨ε, rfl⟩ := exists_map_homMk_eq FD₁ dd.isPairSpan.fst_complete.1 ε'
    refine ⟨ε, ?_⟩
    refine @isIso_of_reflects_iso _ _ _ _ _ _ _ FD ?_ _
    simp only [homMk_compFunctor_obj, Functor.map_comp, Fp.map_comp, Fd.map_comp, Fl.map_comp,
      Fr.map_comp, hidA, hidD, Bicategory.whiskerLeft_id, Category.comp_id]
    exact hε

end Transposition

end HigherFusion

end
