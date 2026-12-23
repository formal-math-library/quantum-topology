import Canon.InfinityCat.RelativeTensor
import Mathlib.Data.Finset.Sort
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Monotone maps to `[2]` without endomorphisms

A monotone map from `[a]` to `[2]` has no endomorphism over `[2]` except the identity exactly when
it is injective.  So it is determined by its image, a non-empty subset of `{0, 1, 2}`.

## Main definitions and results

* `ComparisonTheorems.IntervalModules.face s`: the injective map with the image `s`.
* `ComparisonTheorems.IntervalModules.eq_face`: a map without endomorphisms is the face of its image.
* `ComparisonTheorems.IntervalModules.card_rigid_cellular`: there are six such maps without jumps.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

namespace ComparisonTheorems.IntervalModules

/-- The increasing enumeration of a non-empty subset of `{0, 1, 2}`. -/
def faceEmb (s : Finset (Fin 3)) (hs : s.Nonempty) : Fin (s.card - 1 + 1) ↪o Fin 3 :=
  s.orderEmbOfFin (Nat.sub_add_cancel hs.card_pos).symm

/-- The injective monotone map to `[2]` with a given image. -/
def face (s : Finset (Fin 3)) (hs : s.Nonempty) : Over (DeltaN.of.{u} DeltaN.two) :=
  Over.mk (Y := DeltaN.of fun _ => ⦋s.card - 1⦌)
    (fun _ => SimplexCategory.mkHom (faceEmb s hs).toOrderHom :
      (DeltaN.of fun _ => ⦋s.card - 1⦌) ⟶ DeltaN.of DeltaN.two)

theorem hom_app_left {X Y : Over (DeltaN.of.{u} DeltaN.two)} (f : X ⟶ Y)
    (i : Fin ((X.left.shape 0).len + 1)) :
    (Y.hom 0).toOrderHom ((f.left 0).toOrderHom i) = (X.hom 0).toOrderHom i :=
  congrArg (fun h : X.left ⟶ DeltaN.of.{u} DeltaN.two => (h 0).toOrderHom i) (Over.w f)

/-- A monotone map is injective if it has no endomorphism except the identity. -/
theorem strictMono_of_subsingleton (X : Over (DeltaN.of.{u} DeltaN.two)) [Subsingleton (X ⟶ X)] :
    StrictMono (X.hom 0).toOrderHom := by
  refine Fin.strictMono_iff_lt_succ.2 fun l =>
    (OrderHom.monotone _ (Fin.castSucc_le_succ l)).lt_of_ne fun h => ?_
  let g : Fin ((X.left.shape 0).len + 1) →o Fin ((X.left.shape 0).len + 1) :=
    ⟨fun x => if x = l.succ then l.castSucc else x, fun x y hxy => by
      dsimp only
      split_ifs with h₁ h₂ h₂
      · exact le_rfl
      · exact (Fin.castSucc_le_succ l).trans (h₁ ▸ hxy)
      · exact Fin.le_castSucc_iff.2 ((h₂ ▸ hxy).lt_of_ne h₁)
      · exact hxy⟩
  let f : X ⟶ X := Over.homMk (fun k => Subsingleton.elim 0 k ▸ SimplexCategory.mkHom g :
    X.left ⟶ X.left) (funext fun k => by
      obtain rfl : k = 0 := Subsingleton.elim _ _
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
      change (X.hom 0).toOrderHom (if x = l.succ then l.castSucc else x) = (X.hom 0).toOrderHom x
      split_ifs with hx
      · rw [hx, h]
      · rfl)
  have hf : l.castSucc = l.succ := (if_pos rfl).symm.trans
    (congrArg (fun f : X ⟶ X => (f.left 0).toOrderHom l.succ) (Subsingleton.elim f (𝟙 X)))
  exact (Fin.castSucc_lt_succ (i := l)).ne hf

/-- The image of a monotone map to `[2]`. -/
def image (X : Over (DeltaN.of.{u} DeltaN.two)) : Finset (Fin 3) :=
  Finset.univ.image (X.hom 0).toOrderHom

theorem image_face (s : Finset (Fin 3)) (hs : s.Nonempty) : image (face.{u} s hs) = s :=
  s.image_orderEmbOfFin_univ (Nat.sub_add_cancel hs.card_pos).symm

theorem nonempty_image (X : Over (DeltaN.of.{u} DeltaN.two)) : (image X).Nonempty :=
  Finset.univ_nonempty.image _

/-- A map without endomorphisms except the identity is determined by its image. -/
theorem eq_face (X : Over (DeltaN.of.{u} DeltaN.two)) [hX : Subsingleton (X ⟶ X)] :
    X = face (image X) (nonempty_image X) := by
  have key : ∀ (s : Finset (Fin 3)) (hs : s.Nonempty) (m : ℕ)
      (f : (DeltaN.of.{u} fun _ => ⦋m⦌) ⟶ DeltaN.of DeltaN.two), StrictMono (f 0).toOrderHom →
      Finset.univ.image (f 0).toOrderHom = s → Over.mk f = face s hs := by
    intro s hs m f hf h
    obtain rfl : m = s.card - 1 := by
      rw [← h, Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
      rfl
    refine congrArg Over.mk (funext fun k => ?_)
    obtain rfl : k = 0 := Subsingleton.elim _ _
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ ?_)
    exact Finset.orderEmbOfFin_unique (Nat.sub_add_cancel hs.card_pos).symm
      (fun x => h.subset (Finset.mem_image_of_mem _ (Finset.mem_univ x))) hf
  have hm := strictMono_of_subsingleton X
  obtain ⟨⟨L⟩, ⟨⟨⟩⟩, f⟩ := X
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, L = fun _ => ⦋m⦌ :=
    ⟨(L 0).len, funext fun k => by rw [Subsingleton.elim k 0]⟩
  exact key _ _ m f hm rfl

/-- The identity is the only endomorphism of an injective map. -/
instance (s : Finset (Fin 3)) (hs : s.Nonempty) : Subsingleton (face.{u} s hs ⟶ face s hs) := by
  refine ⟨fun f g => Over.OverMorphism.ext (funext fun k => ?_)⟩
  obtain rfl : k = 0 := Subsingleton.elim _ _
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
  exact (faceEmb s hs).injective ((hom_app_left f x).trans (hom_app_left g x).symm)

theorem subsingleton_op_iff {C : Type u} [Category.{0} C] (X : Cᵒᵖ) :
    Subsingleton (X ⟶ X) ↔ Subsingleton (X.unop ⟶ X.unop) :=
  (opEquiv X X).subsingleton_congr

theorem exists_faceEmb_eq {s : Finset (Fin 3)} (hs : s.Nonempty) {x : Fin 3} (hx : x ∈ s) :
    ∃ i, faceEmb s hs i = x :=
  (s.range_orderEmbOfFin (Nat.sub_add_cancel hs.card_pos).symm).superset hx

theorem faceEmb_mem {s : Finset (Fin 3)} (hs : s.Nonempty) (i) : faceEmb s hs i ∈ s :=
  s.orderEmbOfFin_mem _ i

/-- A face is a map without jumps if and only if it has a vertex `1` between `0` and `2`. -/
theorem cellular_face_iff (s : Finset (Fin 3)) (hs : s.Nonempty) :
    DeltaN.cellular.{u} DeltaN.two (face s hs) ↔ (0 ∈ s → 2 ∈ s → 1 ∈ s) := by
  constructor
  · intro h h₀ h₂
    obtain ⟨i, hi⟩ := exists_faceEmb_eq hs h₀
    obtain ⟨j, hj⟩ := exists_faceEmb_eq hs h₂
    have hij : i < j := (faceEmb s hs).lt_iff_lt.1 (by rw [hi, hj]; decide)
    obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.2 (hij.trans_le (Fin.le_last j)).ne
    have h₁ : (faceEmb s hs l.succ : ℕ) ≤ faceEmb s hs l.castSucc + 1 := h 0 l
    have h₃ : faceEmb s hs l.castSucc < faceEmb s hs l.succ :=
      (faceEmb s hs).lt_iff_lt.2 Fin.castSucc_lt_succ
    have h₄ : faceEmb s hs l.succ = 1 := by
      rw [hi] at h₁ h₃
      exact Fin.ext (le_antisymm h₁ h₃)
    exact h₄ ▸ faceEmb_mem hs _
  · intro h k (l : Fin (s.card - 1))
    by_contra! hl
    change (faceEmb s hs l.castSucc + 1 : ℕ) < faceEmb s hs l.succ at hl
    obtain ⟨h₀, h₂⟩ : faceEmb s hs l.castSucc = 0 ∧ faceEmb s hs l.succ = 2 := by omega
    obtain ⟨m, hm⟩ := exists_faceEmb_eq hs (h (h₀ ▸ faceEmb_mem hs _) (h₂ ▸ faceEmb_mem hs _))
    have h₃ : l.castSucc < m := (faceEmb s hs).lt_iff_lt.1 (by rw [h₀, hm]; decide)
    have h₄ : m < l.succ := (faceEmb s hs).lt_iff_lt.1 (by rw [h₂, hm]; decide)
    exact h₃.not_ge (Fin.le_castSucc_iff.2 h₄)

/-- Six monotone maps to `[2]` without jumps have no endomorphism except the identity. -/
theorem card_rigid_cellular :
    Nat.card {X : (DeltaN.CellOver.{u} DeltaN.two)ᵒᵖ // Subsingleton (X ⟶ X)} = 6 := by
  have hX (X : (DeltaN.CellOver.{u} DeltaN.two)ᵒᵖ) :
      Subsingleton (X ⟶ X) ↔ Subsingleton (X.unop.obj ⟶ X.unop.obj) :=
    (subsingleton_op_iff X).trans
      (DeltaN.cellular.{u} DeltaN.two).fullyFaithfulι.homEquiv.subsingleton_congr
  let e : {X : (DeltaN.CellOver.{u} DeltaN.two)ᵒᵖ // Subsingleton (X ⟶ X)} ≃
      {s : Finset (Fin 3) // s.Nonempty ∧ (0 ∈ s → 2 ∈ s → 1 ∈ s)} :=
    { toFun X := ⟨image X.1.unop.obj, nonempty_image _, (cellular_face_iff _ _).1
        (eq_face X.1.unop.obj (hX := (hX _).1 X.2) ▸ X.1.unop.property)⟩
      invFun s := ⟨op ⟨face s.1 s.2.1, (cellular_face_iff _ _).2 s.2.2⟩, (hX _).2 inferInstance⟩
      left_inv X := Subtype.ext (congrArg op (ObjectProperty.FullSubcategory.ext
        (eq_face X.1.unop.obj (hX := (hX _).1 X.2)).symm))
      right_inv s := Subtype.ext (image_face _ _) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

end ComparisonTheorems.IntervalModules
