import Canon.AlgebraicGeometry.EllipticCurve.TateModule
import Canon.Lemmas.ComplementaryLemmas.EtalePush.Basic
import Canon.Lemmas.ComplementaryLemmas.EtalePush.SymPower
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Characters of the torsion of a commutative group scheme

For an elliptic curve `f : E → S` and `N` invertible on `S`, the étale sheaf `R¹f_* ℤ/N` is the sheaf
of homomorphisms `E_N → ℤ/N`. This file describes it by locally constant functions on `E_N` with
values in `ℚ/ℤ`, with its symmetric powers and its pull-backs along homomorphisms. In this form the
reduction from `ℤ/M` to `ℤ/N` is the restriction of characters from `E_M` to `E_N`.

## Main definitions

* `ComplementaryLemmas.torsionScheme`: the kernel `E_N` of multiplication by `N`.
* `ComplementaryLemmas.torsionDual`: the locally constant characters of `E_N`.
* `ComplementaryLemmas.torsionSymSystem`: the presheaves `V ↦ Sym^k Hom_V(E_{ℓ^m}, ℤ/ℓ^m)`.
* `ComplementaryLemmas.torsionSymSystem.comap`: their pull-back along a homomorphism.
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas

variable {S : Scheme.{u}} (E : CommGrp (Over S)) (N : ℕ)

/-- The kernel `E_N` of multiplication by `N` on a commutative group scheme `E`. -/
def torsionScheme : Over S := equalizer ((𝟙 E.X : E.X ⟶ E.X) ^ N) 1

/-- The inclusion `E_N → E`. -/
def torsionScheme.ι : torsionScheme E N ⟶ E.X := equalizer.ι _ _

lemma torsionScheme.ι_pow : torsionScheme.ι E N ^ N = 1 := by
  have h := equalizer.condition ((𝟙 E.X : E.X ⟶ E.X) ^ N) 1
  rw [MonObj.comp_pow, Category.comp_id, MonObj.comp_one] at h
  exact h

variable {E N} in
/-- A point of `E` killed by `N` is a point of `E_N`. -/
def torsionScheme.point {T : Over S} (x : T ⟶ E.X) (hx : x ^ N = 1) : T ⟶ torsionScheme E N :=
  equalizer.lift x (by rw [MonObj.comp_pow, Category.comp_id, MonObj.comp_one, hx])

variable {E N} in
@[reassoc (attr := simp)]
lemma torsionScheme.point_ι {T : Over S} (x : T ⟶ E.X) (hx : x ^ N = 1) :
    torsionScheme.point x hx ≫ torsionScheme.ι E N = x :=
  equalizer.lift_ι _ _

instance : Mono (torsionScheme.ι E N) := inferInstanceAs (Mono (equalizer.ι _ _))

/-- The locally constant characters `E_N → ℚ/ℤ` over an `S`-scheme `V`: the locally constant
functions on `E_N ×_S V` that are additive on `T`-valued points. For `N` invertible on `V` these
are the homomorphisms `E_N → ℤ/N` over `V`. -/
def torsionDual (V : Over S) :
    AddSubgroup ((torsionScheme E N ⊗ V).left → AddCircle (1 : ℚ)) where
  carrier := {χ | IsLocallyConstant χ ∧
    ∀ (T : Over S) (v : T ⟶ V) (x y z : T ⟶ torsionScheme E N),
      (x ≫ torsionScheme.ι E N) * (y ≫ torsionScheme.ι E N) = z ≫ torsionScheme.ι E N →
      ∀ t : T.left, χ ((lift z v).left t) = χ ((lift x v).left t) + χ ((lift y v).left t)}
  zero_mem' := ⟨IsLocallyConstant.const 0, fun _ _ _ _ _ _ _ ↦ (add_zero _).symm⟩
  add_mem' {χ ψ} hχ hψ := ⟨hχ.1.add hψ.1, fun T v x y z h t ↦ by
    simp only [Pi.add_apply, hχ.2 T v x y z h t, hψ.2 T v x y z h t]
    abel⟩
  neg_mem' {χ} hχ := ⟨hχ.1.neg, fun T v x y z h t ↦ by
    simp only [Pi.neg_apply, hχ.2 T v x y z h t]
    abel⟩

/-- Restriction of characters along `W → V`. -/
def torsionDual.map {V W : Over S} (f : W ⟶ V) : torsionDual E N V →+ torsionDual E N W where
  toFun χ := ⟨fun z ↦ χ.1 ((torsionScheme E N ◁ f).left z),
    χ.2.1.comp_continuous (torsionScheme E N ◁ f).left.continuous, fun T v x y z h t ↦ by
      have e (x : T ⟶ torsionScheme E N) :
          (torsionScheme E N ◁ f).left ((lift x v).left t) = (lift x (v ≫ f)).left t := by
        rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_whiskerLeft]
      beta_reduce
      rw [e, e, e]
      exact χ.2.2 T (v ≫ f) x y z h t⟩
  map_zero' := rfl
  map_add' _ _ := rfl

lemma torsionDual.map_id (V : Over S) :
    torsionDual.map E N (𝟙 V) = AddMonoidHom.id _ := by
  ext χ z
  change χ.1 ((torsionScheme E N ◁ 𝟙 V).left z) = χ.1 z
  rw [whiskerLeft_id]
  rfl

lemma torsionDual.map_comp {U V W : Over S} (f : W ⟶ V) (g : V ⟶ U) :
    torsionDual.map E N (f ≫ g) = (torsionDual.map E N f).comp (torsionDual.map E N g) := by
  ext χ z
  change χ.1 ((torsionScheme E N ◁ (f ≫ g)).left z) =
    χ.1 ((torsionScheme E N ◁ g).left ((torsionScheme E N ◁ f).left z))
  rw [MonoidalCategory.whiskerLeft_comp]
  rfl

variable {N} in
/-- The inclusion `E_N → E_M` for `N ∣ M`. -/
def torsionScheme.incl {M : ℕ} (h : N ∣ M) : torsionScheme E N ⟶ torsionScheme E M :=
  torsionScheme.point (torsionScheme.ι E N) (by
    obtain ⟨c, rfl⟩ := h
    rw [pow_mul, torsionScheme.ι_pow, one_pow])

variable {N} in
/-- Restriction of characters of `E_M` to `E_N`, for `N ∣ M`. -/
def torsionDual.restrict {M : ℕ} (h : N ∣ M) (V : Over S) : torsionDual E M V →+ torsionDual E N V where
  toFun χ := ⟨fun z ↦ χ.1 ((torsionScheme.incl E h ▷ V).left z),
    χ.2.1.comp_continuous (torsionScheme.incl E h ▷ V).left.continuous, fun T v x y z hz t ↦ by
      have e (x : T ⟶ torsionScheme E N) :
          (torsionScheme.incl E h ▷ V).left ((lift x v).left t) =
            (lift (x ≫ torsionScheme.incl E h) v).left t := by
        rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_whiskerRight]
      beta_reduce
      rw [e, e, e]
      refine χ.2.2 T v _ _ _ ?_ t
      simpa only [Category.assoc, torsionScheme.incl, torsionScheme.point_ι] using hz⟩
  map_zero' := rfl
  map_add' _ _ := rfl

lemma torsionScheme.incl_self : torsionScheme.incl E (dvd_refl N) = 𝟙 _ := by
  rw [← cancel_mono (torsionScheme.ι E N), torsionScheme.incl, torsionScheme.point_ι,
    Category.id_comp]

lemma torsionScheme.incl_incl {M L : ℕ} (h : N ∣ M) (h' : M ∣ L) :
    torsionScheme.incl E h ≫ torsionScheme.incl E h' = torsionScheme.incl E (h.trans h') := by
  rw [← cancel_mono (torsionScheme.ι E L)]
  simp only [torsionScheme.incl, Category.assoc, torsionScheme.point_ι]

lemma torsionDual.restrict_self (V : Over S) :
    torsionDual.restrict E (dvd_refl N) V = AddMonoidHom.id _ := by
  ext χ z
  change χ.1 ((torsionScheme.incl E (dvd_refl N) ▷ V).left z) = χ.1 z
  rw [torsionScheme.incl_self, id_whiskerRight]
  rfl

lemma torsionDual.restrict_restrict {M L : ℕ} (h : N ∣ M) (h' : M ∣ L) (V : Over S) :
    torsionDual.restrict E (h.trans h') V =
      (torsionDual.restrict E h V).comp (torsionDual.restrict E h' V) := by
  ext χ z
  change χ.1 ((torsionScheme.incl E (h.trans h') ▷ V).left z) =
    χ.1 ((torsionScheme.incl E h' ▷ V).left ((torsionScheme.incl E h ▷ V).left z))
  rw [← torsionScheme.incl_incl, comp_whiskerRight]
  rfl

lemma torsionDual.restrict_map {M : ℕ} (h : N ∣ M) {V W : Over S} (f : W ⟶ V) :
    (torsionDual.restrict E h W).comp (torsionDual.map E M f) =
      (torsionDual.map E N f).comp (torsionDual.restrict E h V) := by
  ext χ z
  change χ.1 ((torsionScheme E M ◁ f).left ((torsionScheme.incl E h ▷ W).left z)) =
    χ.1 ((torsionScheme.incl E h ▷ V).left ((torsionScheme E N ◁ f).left z))
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Over.comp_left, ← Over.comp_left,
    whisker_exchange]

/-- The presheaf `V ↦ ℤ/N ⊗ Sym^k Hom_V(E_N, ℚ/ℤ)` on the small étale site of `S`. -/
def torsionSym (k : ℕ) : S.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj V := .of (ZMod N ⊗[ℤ] Sym[ℤ]^k (torsionDual E N ((Etale.forget S).obj V.unop)))
  map f := AddCommGrpCat.ofHom (symModMap k dvd_rfl
    (torsionDual.map E N ((Etale.forget S).map f.unop)))
  map_id V := by
    rw [unop_id, CategoryTheory.Functor.map_id, torsionDual.map_id, symModMap_id]
    rfl
  map_comp f g := by
    rw [unop_comp, Functor.map_comp, torsionDual.map_comp, symModMap_comp k dvd_rfl dvd_rfl]
    rfl

variable {N} in
/-- Reduction of the coefficients from `ℤ/M` to `ℤ/N`, for `N ∣ M`. -/
def torsionSym.reduce (k : ℕ) {M : ℕ} (h : N ∣ M) : torsionSym E M k ⟶ torsionSym E N k where
  app V := AddCommGrpCat.ofHom (symModMap k h (torsionDual.restrict E h _))
  naturality V W f := by
    change AddCommGrpCat.ofHom ((symModMap k h (torsionDual.restrict E h _)).comp
      (symModMap k dvd_rfl (torsionDual.map E M ((Etale.forget S).map f.unop)))) =
        AddCommGrpCat.ofHom ((symModMap k dvd_rfl
          (torsionDual.map E N ((Etale.forget S).map f.unop))).comp
            (symModMap k h (torsionDual.restrict E h _)))
    rw [← symModMap_comp, ← symModMap_comp, torsionDual.restrict_map]

lemma torsionSym.reduce_self (k : ℕ) : torsionSym.reduce E k (dvd_refl N) = 𝟙 _ := by
  ext V : 2
  change AddCommGrpCat.ofHom (symModMap k dvd_rfl (torsionDual.restrict E dvd_rfl _)) = _
  rw [torsionDual.restrict_self, symModMap_id]
  rfl

lemma torsionSym.reduce_reduce (k : ℕ) {M L : ℕ} (h : N ∣ M) (h' : M ∣ L) :
    torsionSym.reduce E k h' ≫ torsionSym.reduce E k h = torsionSym.reduce E k (h.trans h') := by
  ext V : 2
  change AddCommGrpCat.ofHom ((symModMap k h (torsionDual.restrict E h _)).comp
    (symModMap k h' (torsionDual.restrict E h' _))) =
      AddCommGrpCat.ofHom (symModMap k (h.trans h') (torsionDual.restrict E (h.trans h') _))
  rw [← symModMap_comp, ← torsionDual.restrict_restrict]

section Pullback

open scoped Obj

variable {X Y : Scheme.{u}} (q : Y ⟶ X) (E : CommGrp (Over X))

/-- `T`-valued points of `E ×_X Y`, for `T → Y`, are `T`-valued points of `E`. -/
def pullbackPointsEquiv (T : Over Y) :
    (T ⟶ ((Over.pullback q).mapCommGrp.obj E).X) ≃* ((Over.map q).obj T ⟶ E.X) :=
  MulEquiv.symm
    { (Over.mapPullbackAdj q).homEquiv T E.X with
      map_mul' := fun a b ↦ by
        change (Over.mapPullbackAdj q).homEquiv _ _ _ =
          (Over.mapPullbackAdj q).homEquiv _ _ _ * (Over.mapPullbackAdj q).homEquiv _ _ _
        rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
          Functor.map_mul, MonObj.comp_mul]
        rfl }

lemma pullbackPointsEquiv_comp {T T' : Over Y} (f : T' ⟶ T)
    (x : T ⟶ ((Over.pullback q).mapCommGrp.obj E).X) :
    pullbackPointsEquiv q E T' (f ≫ x) = (Over.map q).map f ≫ pullbackPointsEquiv q E T x :=
  (Over.mapPullbackAdj q).homEquiv_naturality_left_symm f x

variable {q E} {E' : CommGrp (Over Y)} (φ : E' ⟶ (Over.pullback q).mapCommGrp.obj E) (N : ℕ)

/-- The map `E'_N → E_N` over `q : Y → X` of a homomorphism `φ : E' → E ×_X Y`. -/
def torsionScheme.mapOver : (Over.map q).obj (torsionScheme E' N) ⟶ torsionScheme E N :=
  torsionScheme.point (pullbackPointsEquiv q E _ (torsionScheme.ι E' N ≫ φ.hom.hom.hom)) (by
    rw [← map_pow, ← MonObj.pow_comp, torsionScheme.ι_pow, MonObj.one_comp, map_one])

lemma torsionScheme.map_mapOver_ι {T : Over Y} (x : T ⟶ torsionScheme E' N) :
    ((Over.map q).map x ≫ torsionScheme.mapOver φ N) ≫ torsionScheme.ι E N =
      pullbackPointsEquiv q E T ((x ≫ torsionScheme.ι E' N) ≫ φ.hom.hom.hom) := by
  rw [Category.assoc, torsionScheme.mapOver, torsionScheme.point_ι, ← pullbackPointsEquiv_comp,
    Category.assoc]

/-- The map `E'_N ×_Y W → E_N ×_X V` over `W → V` of a homomorphism `φ : E' → E ×_X Y`. -/
def torsionScheme.mapProd {V : Over X} {W : Over Y} (f : (Over.map q).obj W ⟶ V) :
    (Over.map q).obj (torsionScheme E' N ⊗ W) ⟶ torsionScheme E N ⊗ V :=
  lift ((Over.map q).map (fst _ _) ≫ torsionScheme.mapOver φ N) ((Over.map q).map (snd _ _) ≫ f)

lemma torsionScheme.map_lift_mapProd {V : Over X} {W : Over Y} (f : (Over.map q).obj W ⟶ V)
    {T : Over Y} (x : T ⟶ torsionScheme E' N) (w : T ⟶ W) :
    (Over.map q).map (lift x w) ≫ torsionScheme.mapProd φ N f =
      lift ((Over.map q).map x ≫ torsionScheme.mapOver φ N) ((Over.map q).map w ≫ f) := by
  rw [torsionScheme.mapProd, comp_lift, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    lift_fst, lift_snd]

/-- The pull-back `χ ↦ χ ∘ φ` of characters. -/
def torsionDual.comap {V : Over X} {W : Over Y} (f : (Over.map q).obj W ⟶ V) :
    torsionDual E N V →+ torsionDual E' N W where
  toFun χ := ⟨fun z ↦ χ.1 ((torsionScheme.mapProd φ N f).left z),
    χ.2.1.comp_continuous (torsionScheme.mapProd φ N f).left.continuous, fun T w x y z h t ↦ by
      have e (x : T ⟶ torsionScheme E' N) :
          (torsionScheme.mapProd φ N f).left ((lift x w).left t) =
            (lift ((Over.map q).map x ≫ torsionScheme.mapOver φ N)
              ((Over.map q).map w ≫ f)).left t := by
        rw [← torsionScheme.map_lift_mapProd, Over.comp_left, Scheme.Hom.comp_apply]
        rfl
      beta_reduce
      rw [e, e, e]
      refine χ.2.2 ((Over.map q).obj T) _ _ _ _ ?_ t
      rw [torsionScheme.map_mapOver_ι, torsionScheme.map_mapOver_ι, torsionScheme.map_mapOver_ι,
        ← map_mul, ← MonObj.mul_comp, h]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

lemma torsionDual.comap_map {V V' : Over X} {W W' : Over Y} (f : (Over.map q).obj W ⟶ V)
    (f' : (Over.map q).obj W' ⟶ V') (g : W' ⟶ W) (g' : V' ⟶ V)
    (h : f' ≫ g' = (Over.map q).map g ≫ f) :
    (torsionDual.map E' N g).comp (torsionDual.comap φ N f) =
      (torsionDual.comap φ N f').comp (torsionDual.map E N g') := by
  have e : (Over.map q).map (torsionScheme E' N ◁ g) ≫ torsionScheme.mapProd φ N f =
      torsionScheme.mapProd φ N f' ≫ torsionScheme E N ◁ g' := by
    rw [torsionScheme.mapProd, torsionScheme.mapProd, lift_whiskerLeft, comp_lift, Category.assoc,
      h, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
      whiskerLeft_fst, whiskerLeft_snd]
  ext χ z
  change χ.1 ((torsionScheme.mapProd φ N f).left ((torsionScheme E' N ◁ g).left z)) =
    χ.1 ((torsionScheme E N ◁ g').left ((torsionScheme.mapProd φ N f').left z))
  have e' := congrArg (fun m ↦ m.left z) e
  simp only [Over.comp_left, Scheme.Hom.comp_apply, Over.map_map_left] at e'
  exact congrArg χ.1 e'

lemma torsionDual.comap_restrict {M : ℕ} (h : N ∣ M) {V : Over X} {W : Over Y}
    (f : (Over.map q).obj W ⟶ V) :
    (torsionDual.restrict E' h W).comp (torsionDual.comap φ M f) =
      (torsionDual.comap φ N f).comp (torsionDual.restrict E h V) := by
  have e₀ : (Over.map q).map (torsionScheme.incl E' h) ≫ torsionScheme.mapOver φ M =
      torsionScheme.mapOver φ N ≫ torsionScheme.incl E h := by
    rw [← cancel_mono (torsionScheme.ι E M), torsionScheme.map_mapOver_ι, torsionScheme.incl,
      torsionScheme.point_ι, Category.assoc, torsionScheme.incl, torsionScheme.point_ι,
      torsionScheme.mapOver, torsionScheme.point_ι]
  have e : (Over.map q).map (torsionScheme.incl E' h ▷ W) ≫ torsionScheme.mapProd φ M f =
      torsionScheme.mapProd φ N f ≫ torsionScheme.incl E h ▷ V := by
    rw [torsionScheme.mapProd, torsionScheme.mapProd, lift_whiskerRight, comp_lift, Category.assoc,
      ← e₀, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
      whiskerRight_fst, whiskerRight_snd]
  ext χ z
  change χ.1 ((torsionScheme.mapProd φ M f).left ((torsionScheme.incl E' h ▷ W).left z)) =
    χ.1 ((torsionScheme.incl E h ▷ V).left ((torsionScheme.mapProd φ N f).left z))
  have e' := congrArg (fun m ↦ m.left z) e
  simp only [Over.comp_left, Scheme.Hom.comp_apply, Over.map_map_left] at e'
  exact congrArg χ.1 e'

/-- The projection `V ×_X Y → V` of an étale `X`-scheme `V`. -/
def etaleBaseChangeFst (q : Y ⟶ X) (V : X.Etale) :
    (Over.map q).obj ((Etale.forget Y).obj (q.etaleBaseChange.obj V)) ⟶ (Etale.forget X).obj V :=
  Over.homMk (pullback.fst V.hom q) pullback.condition

/-- The pull-back of the coefficients along a homomorphism `φ : E' → E ×_X Y`. -/
def torsionSym.comap (k : ℕ) :
    torsionSym E N k ⟶ q.etaleBaseChange.op ⋙ torsionSym E' N k where
  app V := AddCommGrpCat.ofHom (symModMap k dvd_rfl
    (torsionDual.comap φ N (etaleBaseChangeFst q V.unop)))
  naturality V W f := by
    change AddCommGrpCat.ofHom ((symModMap k dvd_rfl (torsionDual.comap φ N
      (etaleBaseChangeFst q W.unop))).comp
      (symModMap k dvd_rfl (torsionDual.map E N ((Etale.forget X).map f.unop)))) =
        AddCommGrpCat.ofHom ((symModMap k dvd_rfl (torsionDual.map E' N
          ((Etale.forget Y).map (q.etaleBaseChange.map f.unop)))).comp
            (symModMap k dvd_rfl (torsionDual.comap φ N (etaleBaseChangeFst q V.unop))))
    rw [← symModMap_comp, ← symModMap_comp, torsionDual.comap_map]
    ext1
    exact (pullback.lift_fst _ _ _).symm

variable {N} in
lemma torsionSym.comap_reduce (k : ℕ) {M : ℕ} (h : N ∣ M) :
    torsionSym.comap φ M k ≫ Functor.whiskerLeft q.etaleBaseChange.op (torsionSym.reduce E' k h) =
      torsionSym.reduce E k h ≫ torsionSym.comap φ N k := by
  ext V : 2
  change AddCommGrpCat.ofHom ((symModMap k h (torsionDual.restrict E' h _)).comp
    (symModMap k dvd_rfl (torsionDual.comap φ M (etaleBaseChangeFst q V.unop)))) =
      AddCommGrpCat.ofHom ((symModMap k dvd_rfl (torsionDual.comap φ N
        (etaleBaseChangeFst q V.unop))).comp (symModMap k h (torsionDual.restrict E h _)))
  rw [← symModMap_comp, ← symModMap_comp, torsionDual.comap_restrict]

/-- The presheaves `V ↦ Sym^k Hom_V(E_{ℓ^m}, ℤ/ℓ^m)`, for varying `m`. -/
@[simps]
def torsionSymSystem (E : CommGrp (Over X)) (ℓ k : ℕ) : ℕᵒᵖ ⥤ X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj m := torsionSym E (ℓ ^ m.unop) k
  map g := torsionSym.reduce E k (pow_dvd_pow ℓ (leOfHom g.unop))
  map_id _ := torsionSym.reduce_self E _ k
  map_comp _ _ := (torsionSym.reduce_reduce E _ k _ _).symm

/-- The pull-back of these presheaves along a homomorphism `φ : E' → E ×_X Y`. -/
def torsionSymSystem.comap (ℓ k : ℕ) : torsionSymSystem E ℓ k ⟶
    torsionSymSystem E' ℓ k ⋙ (Functor.whiskeringLeft _ _ _).obj q.etaleBaseChange.op where
  app m := torsionSym.comap φ (ℓ ^ m.unop) k
  naturality _ _ g := (torsionSym.comap_reduce φ k (pow_dvd_pow ℓ (leOfHom g.unop))).symm

end Pullback

end ComplementaryLemmas
