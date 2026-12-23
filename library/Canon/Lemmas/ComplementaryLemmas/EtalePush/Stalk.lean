import Canon.Lemmas.ComplementaryLemmas.EtalePush.Injective
import Mathlib.AlgebraicGeometry.Sites.EtalePoint

/-!
# Stalks of inverse images of étale sheaves

Let `q : Y ⟶ X` be a morphism of schemes and `u : F ⟶ q_* G` a map that makes `G` the inverse image
of the étale sheaf `F`. At every geometric point of `Y`, the stalk of `G` is that of `F`
(`ComplementaryLemmas.bijective_stalkPullback`).
-/

universe u

open CategoryTheory Limits Opposite

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace ComplementaryLemmas

open AlgebraicGeometry AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} {q : Y ⟶ X} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  {y : Spec (.of Ω) ⟶ Y} {x : Spec (.of Ω) ⟶ X}

/-- A geometric point of an étale `X`-scheme `V`, over the image of a geometric point of `Y`, as a
geometric point of `V ×_X Y`. -/
def geomLift (h : y ≫ q = x) {V : X.Etale} (v : (pointSmallEtale x).fiber.obj V) :
    (pointSmallEtale y).fiber.obj (q.etaleBaseChange.obj V) :=
  Over.homMk (pullback.lift v.left y (by
    rw [h]
    exact Over.w v)) (pullback.lift_snd _ _ _)

lemma map_geomLift (h : y ≫ q = x) {V W : X.Etale} (f : V ⟶ W)
    (v : (pointSmallEtale x).fiber.obj V) :
    (pointSmallEtale y).fiber.map (q.etaleBaseChange.map f) (geomLift h v) =
      geomLift h ((pointSmallEtale x).fiber.map f v) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg ((geomLift h v).left ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ f.left) (pullback.lift_fst _ _ _)).trans ?_
    exact (pullback.lift_fst _ _ _).symm
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg ((geomLift h v).left ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
    exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm

/-- The projection of a geometric point of `V ×_X Y` to `V`. -/
def geomProj (h : y ≫ q = x) {V : X.Etale}
    (z : (pointSmallEtale y).fiber.obj (q.etaleBaseChange.obj V)) :
    (pointSmallEtale x).fiber.obj V :=
  Over.homMk (z.left ≫ pullback.fst V.hom q) (by
    have h1 : z.left ≫ pullback.snd V.hom q = y := Over.w z
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (z.left ≫ ·) pullback.condition).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ q) h1).trans h)

lemma geomLift_geomProj (h : y ≫ q = x) {V : X.Etale}
    (z : (pointSmallEtale y).fiber.obj (q.etaleBaseChange.obj V)) :
    geomLift h (geomProj h z) = z := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact pullback.lift_fst _ _ _
  · exact (pullback.lift_snd _ _ _).trans (Over.w z).symm

lemma geomProj_geomLift (h : y ≫ q = x) {V : X.Etale} (v : (pointSmallEtale x).fiber.obj V) :
    geomProj h (geomLift h v) = v :=
  Over.OverMorphism.ext (pullback.lift_fst _ _ _)

lemma map_geomProj (h : y ≫ q = x) {V W : X.Etale} (f : V ⟶ W)
    (z : (pointSmallEtale y).fiber.obj (q.etaleBaseChange.obj V)) :
    (pointSmallEtale x).fiber.map f (geomProj h z) =
      geomProj h ((pointSmallEtale y).fiber.map (q.etaleBaseChange.map f) z) := by
  conv_rhs => rw [← geomLift_geomProj h z, map_geomLift, geomProj_geomLift]

variable {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    {G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}} (u : F ⟶ (etalePush q).obj G)

/-- The map of stalks induced by a pull-back of sections. -/
def stalkPullback (h : y ≫ q = x) :
    (pointSmallEtale x).presheafFiber.obj F.obj ⟶ (pointSmallEtale y).presheafFiber.obj G.obj :=
  (pointSmallEtale x).presheafFiberDesc
    (fun V v ↦ u.hom.app (op V) ≫ (pointSmallEtale y).toPresheafFiber _ (geomLift h v) G.obj)
    fun V W f v ↦ by
      rw [← map_geomLift, ← GrothendieckTopology.Point.toPresheafFiber_w]
      exact u.hom.naturality_assoc f.op _

/-- If `u` makes `G` the inverse image `q^* F`, then the maps of `G` to a sheaf `K` correspond to
the maps of `F` to `q_* K`. -/
lemma bijective_comp_etalePush_map (hu : IsIso
    (((q.etaleBaseChange.sheafAdjunctionContinuous AddCommGrpCat.{u} _ _).homEquiv F G).symm u))
    (K : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    Function.Bijective fun f : G ⟶ K ↦ u ≫ (etalePush q).map f := by
  let a := q.etaleBaseChange.sheafAdjunctionContinuous AddCommGrpCat.{u} X.smallEtaleTopology
    Y.smallEtaleTopology
  have h (f : G ⟶ K) : u ≫ (etalePush q).map f = a.homEquiv F K ((a.homEquiv F G).symm u ≫ f) := by
    rw [a.homEquiv_naturality_right, Equiv.apply_symm_apply]
  have hu' : IsIso ((a.homEquiv F G).symm u) := hu
  simp only [h]
  exact (a.homEquiv F K).bijective.comp ⟨fun f g hfg ↦ (cancel_epi _).1 hfg, fun g ↦
    ⟨inv ((a.homEquiv F G).symm u) ≫ g, IsIso.hom_inv_id_assoc _ _⟩⟩

lemma toPresheafFiber_stalkPullback (h : y ≫ q = x) (V : X.Etale)
    (v : (pointSmallEtale x).fiber.obj V) :
    (pointSmallEtale x).toPresheafFiber V v F.obj ≫ stalkPullback u h =
      u.hom.app (op V) ≫ (pointSmallEtale y).toPresheafFiber _ (geomLift h v) G.obj :=
  GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc _ _ _ _ _

variable {u} (hu : IsIso
    (((q.etaleBaseChange.sheafAdjunctionContinuous AddCommGrpCat.{u} _ _).homEquiv F G).symm u))

include hu

/-- The stalks of the inverse image are those of the sheaf. -/
theorem bijective_stalkPullback (h : y ≫ q = x) : Function.Bijective (stalkPullback u h) := by
  have hmono : Mono (stalkPullback u h) := by
    let M := (pointSmallEtale x).presheafFiber.obj F.obj
    let w : F ⟶ (etalePush q).obj ((pointSmallEtale y).skyscraperSheaf M) :=
      ⟨{ app V := Pi.lift fun z ↦ (pointSmallEtale x).toPresheafFiber V.unop (geomProj h z) F.obj
         naturality V W f := by
          refine Pi.hom_ext _ _ fun z ↦ ?_
          refine (Category.assoc _ _ _).trans ?_
          refine (congrArg (F.obj.map f ≫ ·) (Pi.lift_π _ _)).trans ?_
          refine ((pointSmallEtale x).toPresheafFiber_w f.unop (geomProj h z) F.obj).trans ?_
          rw [map_geomProj]
          refine (Pi.lift_π (fun z ↦ (pointSmallEtale x).toPresheafFiber V.unop
            (geomProj h z) F.obj) _).symm.trans ?_
          refine Eq.trans ?_ (Category.assoc _ _ _).symm
          refine congrArg (_ ≫ ·) ?_
          exact ((Pi.map'_comp_π (f := fun _ ↦ M) (g := fun _ ↦ M)
            ((pointSmallEtale y).fiber.map (q.etaleBaseChange.map f.unop)) (fun _ ↦ 𝟙 M) z).trans
              (Category.comp_id _)).symm }⟩
    obtain ⟨f, hf⟩ := (bijective_comp_etalePush_map u hu _).2 w
    let f' : (pointSmallEtale y).presheafFiber.obj G.obj ⟶ M :=
      (pointSmallEtale y).skyscraperPresheafHomEquiv.symm f.hom
    have h1 : stalkPullback u h ≫ f' = 𝟙 M := by
      refine GrothendieckTopology.Point.presheafFiber_hom_ext _ fun V v ↦ ?_
      rw [← Category.assoc, toPresheafFiber_stalkPullback, Category.assoc]
      refine (congrArg (u.hom.app (op V) ≫ ·)
        ((pointSmallEtale y).toPresheafFiber_skyscraperPresheafHomEquiv_symm f.hom _ _)).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      have h2 : u.hom.app (op V) ≫ f.hom.app (op (q.etaleBaseChange.obj V)) = w.hom.app (op V) :=
        congrArg (fun k ↦ k.hom.app (op V)) hf
      refine (congrArg (· ≫ Pi.π _ _) h2).trans ((Pi.lift_π _ _).trans ?_)
      rw [geomProj_geomLift, Category.comp_id]
    exact mono_of_mono_fac h1
  have hepi : Epi (stalkPullback u h) := ⟨fun {M} a b hab ↦ by
    let e := (pointSmallEtale y).skyscraperPresheafHomEquiv (P := G.obj) (M := M)
    have key (c : (pointSmallEtale y).presheafFiber.obj G.obj ⟶ M) (V : X.Etaleᵒᵖ)
        (z : (pointSmallEtale y).fiber.obj (q.etaleBaseChange.obj V.unop)) :
        (u.hom.app V ≫ (e c).app (op (q.etaleBaseChange.obj V.unop))) ≫ Pi.π (fun _ ↦ M) z =
          (pointSmallEtale x).toPresheafFiber V.unop (geomProj h z) F.obj ≫
            stalkPullback u h ≫ c := by
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (u.hom.app V ≫ ·)
        ((pointSmallEtale y).skyscraperPresheafHomEquiv_app_π c _ z)).trans ?_
      have h2 := toPresheafFiber_stalkPullback u h V.unop (geomProj h z)
      rw [geomLift_geomProj] at h2
      refine (Category.assoc _ _ _).symm.trans ?_
      exact (congrArg (· ≫ c) h2).symm.trans (Category.assoc _ _ _)
    have h1 : u ≫ (etalePush q).map (⟨e a⟩ : G ⟶ (pointSmallEtale y).skyscraperSheaf M) =
        u ≫ (etalePush q).map ⟨e b⟩ := by
      ext V : 3
      refine Pi.hom_ext _ _ fun z ↦ ?_
      exact (key a V z).trans ((congrArg _ hab).trans (key b V z).symm)
    exact e.injective (congrArg (·.hom) ((bijective_comp_etalePush_map u hu _).1 h1))⟩
  exact ⟨(AddCommGrpCat.mono_iff_injective _).1 hmono, (AddCommGrpCat.epi_iff_surjective _).1 hepi⟩

end ComplementaryLemmas
