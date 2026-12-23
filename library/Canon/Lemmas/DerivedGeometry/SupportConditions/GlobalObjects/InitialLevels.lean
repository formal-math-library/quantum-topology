import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.InitialPointRing
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelDiagram
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelZeroHomology
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.ProductLevelsClasses

/-!
# The levels of the initial point over the point of `U`

The point of `X ×_V U` that is initial over the point of `U` of a product of charts has levels,
and they map to the level points by a transformation that is the square at the one-point set.
There both rings are the classical fibre, a Noetherian ring, so the transformation is bijective on
rings at the one-point set, hence at every level.

## Main results

* `DerivedGeometry.SupportConditions.bijective_of_surjective_of_ker_eq`: quotients by one ideal.
* `DerivedGeometry.SupportConditions.ProductLevels.exists_surjective_ker_ySnd`: the ring of the
  level point at the one-point set.
* `DerivedGeometry.SupportConditions.ProductLevels.exists_initialPoint`: the point and its ring.
* `DerivedGeometry.SupportConditions.bijective_map_of_sends`: bijectivity at one point.
* `DerivedGeometry.SupportConditions.ProductLevels.exists_initialLevels`: the levels.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MapEdge (component)
open InfinityCat.MarkedPair (Descends)
open SSet.Truncated.HomotopyCategory (homMk)
open DerivedGeometry.tuplePower (SmallIndex singleton onePoint IsLevelDiagram)
open DerivedGeometry.Prestack (Sends)

noncomputable section

/-- A surjective endomorphism of a Noetherian ring is injective. -/
theorem RingHom.injective_of_surjective_endomorphism {R : Type*} [CommRing R] [IsNoetherianRing R]
    (f : R →+* R) (hf : Function.Surjective f) : Function.Injective f := by
  let p : ℕ → (R →+* R) := fun n => f ^ n
  have hp : ∀ n x, p n x = f^[n] x := fun n x => congrFun (RingHom.coe_pow f n) x
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.2 (inferInstance : IsNoetherian R R)
    ⟨fun n => RingHom.ker (p n), fun a b hab x hx => by
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hab
      rw [RingHom.mem_ker, hp] at hx ⊢
      rw [Function.iterate_add_apply, hx, iterate_map_zero]⟩
  refine (injective_iff_map_eq_zero f).2 fun x hx => ?_
  obtain ⟨y, rfl⟩ := hf.iterate n x
  have h : y ∈ RingHom.ker (p (n + 1)) := by
    rw [RingHom.mem_ker, hp, Function.iterate_succ_apply', hx]
  have h' := (SetLike.ext_iff.1 (hn (n + 1) n.le_succ) y).2 h
  exact (hp n y).symm.trans h'

namespace DerivedGeometry.SupportConditions

/-- A surjection between two quotients of a Noetherian ring by one ideal is bijective. -/
theorem bijective_of_surjective_of_ker_eq {C Q R : Type u} [CommRing C] [IsNoetherianRing C]
    [CommRing Q] [CommRing R] (q : C →+* Q) (r : C →+* R) (hq : Function.Surjective q)
    (hr : Function.Surjective r) (h : RingHom.ker q = RingHom.ker r) (m : Q →+* R)
    (hm : Function.Surjective m) : Function.Bijective m := by
  let e : R ≃+* Q := (RingHom.quotientKerEquivOfSurjective hr).symm.trans
    ((Ideal.quotEquivOfEq h.symm).trans (RingHom.quotientKerEquivOfSurjective hq))
  have := isNoetherianRing_of_surjective C Q q hq
  refine ⟨fun a b hab => ?_, hm⟩
  exact RingHom.injective_of_surjective_endomorphism (e.toRingHom.comp m) (e.surjective.comp hm)
    (congrArg e hab)

variable {k : Type u} [Field k]

/-- The second of two arrows is surjective on algebras when their composite is. -/
theorem surjective_of_map_comp {C : Type*} [Category C] (π : C ⥤ CommAlgCat.{u} k) {a b c : C}
    (φ : a ⟶ b) (ψ : b ⟶ c) (h : Function.Surjective (π.map (φ ≫ ψ)).hom) :
    Function.Surjective (π.map ψ).hom := by
  rw [π.map_comp] at h
  exact Function.Surjective.of_comp h

/-- The maps of edges with equal classes after renaming the ends. -/
theorem sends_of_homMk_ofEq {W : Prestack k} [Quasicategory W.points] {a b a' b' : W.points _⦋0⦌}
    (E : Edge a b) (ha : a = a') (hb : b = b') (E' : Edge a' b')
    (h : homMk (E.ofEq ha hb).toTruncated = homMk E'.toTruncated) {P Q : CommAlgCat.{u} k}
    {φ : P ⟶ Q} (hE : Sends E φ) : Sends E' φ := by
  subst ha hb
  exact hE.of_homMk_eq h

/-- Quotient maps pass along isomorphisms of their sources. -/
theorem exists_surjective_ker_eq {A C R : CommAlgCat.{u} k} (g : A ⟶ R) (e : A ≃ₐ[k] C)
    (I : Ideal C) (hs : Function.Surjective g.hom)
    (hk : RingHom.ker g.hom = I.comap e.toRingEquiv.toRingHom) :
    ∃ r : C →+* R, Function.Surjective r ∧ RingHom.ker r = I :=
  ⟨g.hom.toRingHom.comp e.symm.toRingEquiv.toRingHom, hs.comp e.symm.surjective, Ideal.ext fun x =>
    (SetLike.ext_iff.1 hk (e.symm x)).trans (iff_of_eq (congrArg (· ∈ I) (e.apply_symm_apply x)))⟩

/-- An edge after one that sends a quotient map of a Noetherian ring is bijective on rings, when
their composite is surjective to the quotient by the same ideal. -/
theorem bijective_map_of_sends {Y U : Prestack k} [Quasicategory Y.points] [Quasicategory U.points]
    (pr : Y ⟶ U) {a c : U.points _⦋0⦌} {z z' : Y.points _⦋0⦌}
    (e : Edge a ((Prestack.Hom.points pr).app (op ⦋0⦌) z)) (E : Edge z z') {C R : CommAlgCat.{u} k}
    [IsNoetherianRing C] {φ : C ⟶ R} (hφ : Sends e φ) (hφs : Function.Surjective φ.hom)
    (hc : (Prestack.Hom.points pr).app (op ⦋0⦌) z' = c)
    (r : C →+* (indexFunctor (U.proj ≫ animatedAlgebras.piZero k)).obj
      (SSet.Truncated.HomotopyCategory.mk c))
    (hr : Function.Surjective r) (hker : RingHom.ker φ.hom = RingHom.ker r)
    (h : Function.Surjective ((indexFunctor (U.proj ≫ animatedAlgebras.piZero k)).map
      (homMk e.toTruncated ≫ homMk (E.map (Prestack.Hom.points pr)).toTruncated)).hom) :
    Function.Bijective ((indexFunctor (Y.proj ≫ animatedAlgebras.piZero k)).map
      (homMk E.toTruncated)).hom := by
  subst hc
  let π := indexFunctor (U.proj ≫ animatedAlgebras.piZero k)
  let mid := π.obj (SSet.Truncated.HomotopyCategory.mk ((Prestack.Hom.points pr).app (op ⦋0⦌) z))
  have hR : R = mid :=
    ((congrArg nerveEquiv hφ.target).trans (Equiv.apply_symm_apply _ _)).symm
  subst hR
  refine (bijective_indexFunctor_map_points_iff pr E (E.map (Prestack.Hom.points pr)) rfl
    (π.map (homMk (E.map (Prestack.Hom.points pr)).toTruncated)) (mk₁_indexFunctor_map _ _)).2 ?_
  exact bijective_of_surjective_of_ker_eq φ.hom.toRingHom r hφs hr hker _
    (surjective_of_map_comp π _ _ h)

/-- Bijectivity of the transformation of the levels, with the target of the classes renamed. -/
theorem bijective_component_of_levels_of_eq {Y U : Prestack k} [Quasicategory Y.points]
    [Quasicategory U.points] (pr : Y ⟶ U) {LY yY : nerve SmallIndex.{u} ⟶ Y.points}
    {LU Z : nerve SmallIndex.{u} ⟶ U.points} (hU : IsLevelDiagram LU) (hY : IsLevelDiagram LY)
    (e : Edge (LU.app (op ⦋0⦌) onePoint)
      ((Prestack.Hom.points pr).app (op ⦋0⦌) (LY.app (op ⦋0⦌) onePoint)))
    (hex : ∀ (y : Y.points _⦋0⦌)
      (d : Edge (LU.app (op ⦋0⦌) onePoint) ((Prestack.Hom.points pr).app (op ⦋0⦌) y)),
      ∃ g : Edge (LY.app (op ⦋0⦌) onePoint) y,
        homMk e.toTruncated ≫ homMk (g.map (Prestack.Hom.points pr)).toTruncated =
          homMk d.toTruncated)
    (huniq : ∀ (y : Y.points _⦋0⦌) (g g' : Edge (LY.app (op ⦋0⦌) onePoint) y),
      homMk e.toTruncated ≫ homMk (g.map (Prestack.Hom.points pr)).toTruncated =
        homMk e.toTruncated ≫ homMk (g'.map (Prestack.Hom.points pr)).toTruncated →
      homMk g.toTruncated = homMk g'.toTruncated)
    (hZ : yY ≫ Prestack.Hom.points pr = Z) (g : nerveClasses LU ⟶ nerveClasses Z)
    (hg : ∀ T, Function.Surjective
      ((indexFunctor (U.proj ≫ animatedAlgebras.piZero k)).map (g.app T)).hom)
    (hker : ∀ {T : SmallIndex.{u}} (θ : singleton ⟶ T),
      RingHom.ker ((indexFunctor (U.proj ≫ animatedAlgebras.piZero k)).map (g.app T)).hom ≤
        (RingHom.ker
          ((indexFunctor (U.proj ≫ animatedAlgebras.piZero k)).map (g.app singleton)).hom).map
            ((indexFunctor (U.proj ≫ animatedAlgebras.piZero k)).map
              ((nerveClasses LU).map θ)).hom)
    (H : nerve SmallIndex.{u} ⊗ Δ[1] ⟶ Y.points) (h₀ : ι₀ ≫ H = LY) (h₁ : ι₁ ≫ H = yY)
    (he : homMk e.toTruncated ≫ homMk (((component H h₀ h₁ onePoint).map
        (Prestack.Hom.points pr)).ofEq rfl
          (congrArg (fun F : nerve SmallIndex.{u} ⟶ U.points => F.app (op ⦋0⦌) onePoint)
            hZ)).toTruncated = g.app singleton)
    (hpt : Function.Bijective ((indexFunctor (Y.proj ≫ animatedAlgebras.piZero k)).map
      (homMk (component H h₀ h₁ onePoint).toTruncated)).hom) (T : SmallIndex.{u}) :
    Function.Bijective ((indexFunctor (Y.proj ≫ animatedAlgebras.piZero k)).map
      (homMk (component H h₀ h₁ (nerveEquiv.symm T)).toTruncated)).hom := by
  subst hZ
  exact bijective_component_of_levels pr hU hY e hex huniq g hg hker H h₀ h₁ he hpt T

/-- Composites of classes after renaming the first vertex. -/
theorem comp_eq_comp_of_ofEq {W : SSet.{u}} [Quasicategory W] {a a' b c d f : W _⦋0⦌} (ha : a = a')
    (E₁ : Edge a b) (E₂ : Edge b c) (E₃ : Edge a d) (E₄ : Edge d f) (E₅ : Edge f c)
    (h : homMk (E₁.ofEq ha rfl).toTruncated ≫ homMk E₂.toTruncated =
      homMk (E₃.ofEq ha rfl).toTruncated ≫ homMk E₄.toTruncated ≫ homMk E₅.toTruncated) :
    homMk E₁.toTruncated ≫ homMk E₂.toTruncated =
      homMk E₃.toTruncated ≫ homMk E₄.toTruncated ≫ homMk E₅.toTruncated := by
  subst ha
  exact h

variable [CharZero k] {X V U : Prestack k} [Quasicategory X.points] [Quasicategory V.points]
  [Quasicategory U.points] {f : V ⟶ X} {s : X ⟶ V} {g : U ⟶ V}
  {h : X.points ⊗ Δ[1] ⟶ X.points} {h₀ : ι₀ ≫ h = Prestack.Hom.points (s ≫ f)}
  {h₁ : ι₁ ≫ h = 𝟙 X.points} {m : ℕ} {K : Fin m → Prestack.KoszulChart f s g}
  {Φ' : nerve (ULiftHom.{u + 1} (CommAlgCat.{u} k)) ⊗ Δ[1] ⟶ animatedAlgebras k}
  {D : Prestack.ProductDatum h₀ h₁ K} (P : ProductLevels Φ' D)

/-- The algebra of `U` at the one-point set is Noetherian. -/
theorem ProductLevels.isNoetherianRing_algebras : IsNoetherianRing (P.lU.algebras.obj singleton) :=
  have := D.smooth_C
  have : IsNoetherianRing D.C := Algebra.FiniteType.isNoetherianRing k D.C
  isNoetherianRing_of_ringEquiv D.C (CommAlgCat.algEquivOfIso P.lU.iso).symm.toRingEquiv

include P in
/-- **The ring of the level point at the one-point set** is the classical fibre. -/
theorem ProductLevels.exists_surjective_ker_ySnd (hΦ'₁ : ι₁ ≫ Φ' =
      nerveMap (ULiftHom.down ⋙ discreteModelFunctor k) ≫ modelPoints k) :
    ∃ r : P.lU.algebras.obj singleton →+*
        (indexFunctor (U.proj ≫ animatedAlgebras.piZero k)).obj
          ((nerveClasses P.ySnd).obj singleton),
      Function.Surjective r ∧
        RingHom.ker r =
          (RingHom.ker (P.eps.app singleton).hom).map (P.gamma.app singleton).hom := by
  obtain ⟨H₂, b₀, b₁, hH₂, -⟩ := P.lU.modelEdge_lift
  obtain ⟨Hb, c₀, c₁, hHb, -⟩ := P.square
  have hw : P.lU.modelPts ≫ U.proj =
      nerveMap (P.lU.algebras ⋙ discreteModelFunctor k) ≫ modelPoints k := by
    rw [← b₁, Category.assoc, hH₂, ι₁_comp_assoc, hΦ'₁]
    rfl
  have hZ : P.ySnd ≫ U.proj =
      nerveMap (levelDiagram P.eps P.gamma ⋙ modelFunctor k) ≫ modelPoints k := by
    refine (congrArg (· ≫ U.proj) c₁.symm).trans ((Category.assoc _ _ _).trans ?_)
    rw [hHb, ← Category.assoc, InfinityCat.ι₁_nerveHomotopy]
  have ha := app_mk₀_of_semifreeDiagram (toAnimated k) U.proj
    (P.lU.algebras ⋙ degreeZeroAlgebras k) hw singleton
  have hb := app_mk₀_of_semifreeDiagram (toAnimated k) U.proj (levelDiagram P.eps P.gamma) hZ
    singleton
  obtain ⟨hs, hk⟩ := surjective_and_ker_of_fromTarget U.proj (P.eps.app singleton)
    (P.gamma.app singleton) ha hb ((indexFunctor (U.proj ≫ animatedAlgebras.piZero k)).map
      ((componentClassTransformation Hb c₀ c₁).app singleton))
    (mk₁_indexFunctor_map_of_lift (animatedAlgebras.piZero k) Hb c₀ c₁ hHb singleton
      (yonedaEquiv_component_modelPoints
        (Functor.whiskerRight (fromTargetNat P.eps P.gamma) (modelFunctor k)) singleton))
  exact exists_surjective_ker_eq _ (modelValue U.proj ha) _ hs hk

include P in
/-- **The initial point over the point of `U`**, with its ring. -/
theorem ProductLevels.exists_initialPoint
    (hpush : InfinityCat.HasColimitsOfShape
      (Limits.pushout intervalZero.{u + 1} intervalZero.{u + 1}) (animatedAlgebras k))
    [Quasicategory (Prestack.fibreProduct s g).points] :
    ∃ (z : (Prestack.fibreProduct s g).points _⦋0⦌)
      (e : Edge D.w ((Prestack.Hom.points (Prestack.fibreProduct.snd s g)).app (op ⦋0⦌) z))
      (R : CommAlgCat.{u} k) (φ : P.lU.algebras.obj singleton ⟶ R),
      IsStronglyInitial
        (underObjects.ofEdge (G := Prestack.Hom.points (Prestack.fibreProduct.snd s g)) e) ∧
      Prestack.IsSmoothPoint (Prestack.fibreProduct s g) z ∧
      Sends e φ ∧ Function.Surjective φ.hom ∧
        RingHom.ker φ.hom =
          (RingHom.ker (P.eps.app singleton).hom).map (P.gamma.app singleton).hom := by
  let sn := Prestack.Hom.points (Prestack.fibreProduct.snd s g)
  obtain ⟨q, hq, hqx, hqe⟩ := D.exists_initial
  obtain ⟨q', hq'⟩ := Prestack.exists_isStronglyInitial_of_edge hpush (Prestack.Hom.points s)
    (Prestack.Hom.points_proj s) D.c hq
  obtain ⟨c₀, hc₀⟩ := Prestack.exists_isStronglyInitial_snd s g hq'
  let e₀ : Edge D.w (sn.app (op ⦋0⦌) c₀.1.1) := (slicePointEdge c₀.1.2).ofEq rfl c₀.2.symm
  have hini : IsStronglyInitial (underObjects.ofEdge (G := sn) e₀) := by
    obtain ⟨v, hv, hvx, hve⟩ := underObjects.exists_pointFibreProduct e₀
    obtain rfl : v = c₀ := Subtype.ext (Prod.ext hvx (eq_of_slicePointEdge_eq hve))
    exact hv.1 hc₀
  have hz : Prestack.IsSmoothPoint (Prestack.fibreProduct s g) c₀.1.1 :=
    Prestack.isSmoothPoint_chartPoint sn (Prestack.Hom.points_proj _) D.smooth_w hc₀
  obtain ⟨He, a₀, a₁, ha, han⟩ := P.transformation_eps
  obtain ⟨Hc, d₀, d₁, hd, hdn⟩ := P.transformation_gamma
  have hε : Sends (D.e.ofEq rfl (congrArg ((Prestack.Hom.points s).app (op ⦋0⦌)) hqx.symm))
      (P.eps.app singleton) := by
    have key : ∀ {a b b' : V.points _⦋0⦌} (hb : b = b') (E : Edge a b),
        Sends E (P.eps.app singleton) → Sends (E.ofEq rfl hb) (P.eps.app singleton) := by
      rintro a b _ rfl E h
      exact h
    exact key _ _ (sends_of_homMk_ofEq _ _ _ _ ha (sends_component a₀ a₁ han singleton))
  obtain ⟨R, φ, hφ⟩ := exists_sends_initialPoint hpush s g hq _ hqe.symm D.c hc₀ e₀ rfl hε
    (sends_of_homMk_ofEq _ _ _ _ hd (sends_component d₀ d₁ hdn singleton))
    (P.surjective_eps singleton)
  exact ⟨c₀.1.1, e₀, R, φ, hini, hz, hφ⟩

include P in
/-- **The levels of the initial point**, with the transformation to the level points: it is
bijective on rings and is the square at the one-point set. -/
theorem ProductLevels.exists_initialLevels
    (hpush : InfinityCat.HasColimitsOfShape
      (Limits.pushout intervalZero.{u + 1} intervalZero.{u + 1}) (animatedAlgebras k))
    (hΦ'₁ : ι₁ ≫ Φ' = nerveMap (ULiftHom.down ⋙ discreteModelFunctor k) ≫ modelPoints k)
    (hΦ' : IsInvertibleTransformation Φ') [Quasicategory (Prestack.fibreProduct s g).points] :
    ∃ (LY : nerve SmallIndex.{u} ⟶ (Prestack.fibreProduct s g).points)
      (e : Edge D.w ((Prestack.Hom.points (Prestack.fibreProduct.snd s g)).app (op ⦋0⦌)
        (LY.app (op ⦋0⦌) onePoint)))
      (j : Edge D.w (P.lU.pts.app (op ⦋0⦌) onePoint))
      (b : Edge (P.lU.modelPts.app (op ⦋0⦌) onePoint) (P.ySnd.app (op ⦋0⦌) onePoint)),
      IsStronglyInitial
        (underObjects.ofEdge (G := Prestack.Hom.points (Prestack.fibreProduct.snd s g)) e) ∧
      Prestack.IsSmoothPoint (Prestack.fibreProduct s g) (LY.app (op ⦋0⦌) onePoint) ∧
      (∀ T : SmallIndex.{u}, ∃ c : (((Prestack.fibreProduct s g).pointPowers
          (LY.app (op ⦋0⦌) onePoint)).obj (op (AsSmall.down.obj T).1)) _⦋0⦌,
        IsStronglyInitial c ∧
          ((tuplePower.image _).app (op (AsSmall.down.obj T).1)).app _ c =
            LY.app (op ⦋0⦌) (nerveEquiv.symm T) ∧
          ∀ θ : singleton ⟶ T, ∃ ω : Edge (identityPoint (LY.app (op ⦋0⦌) onePoint))
              ((tuplePower.member _ ((AsSmall.down.map θ).hom PUnit.unit)).app _ c),
            (forgetEdge ω).edge = ((nerve.edgeMk θ).map LY).edge) ∧
      (∀ {X' S : SSet.{u + 1}} [Quasicategory S] {q : X' ⟶ S}, IsCoCartesianFibration q →
        ∀ v : (Prestack.fibreProduct s g).points ⟶ S, Descends q v (InfinityCat.fullSubcomplex _
          (imageVertices (altSlice.forget (SSet.const (LY.app (op ⦋0⦌) onePoint) :
            (Δ[0] : SSet.{u + 1}) ⟶ (Prestack.fibreProduct s g).points)))).ι → Descends q v LY) ∧
      U.proj.app _ j.edge = (discreteEdge P.lU.iso.inv).edge ∧
      IsLevelSquarePoint P.gamma P.section_eps s g singleton
        (x := P.lX.modelPts.app _ onePoint) (w := P.lU.modelPts.app _ onePoint)
        (P.lV.modelPts.app _ onePoint)
        ((P.y ≫ (Prestack.dgPoints _).ι ≫ fst _ _).app _ onePoint) b ∧
      ∃ (H : nerve SmallIndex.{u} ⊗ Δ[1] ⟶ (Prestack.fibreProduct s g).points) (u₀ : ι₀ ≫ H = LY)
        (u₁ : ι₁ ≫ H = P.y ≫ (Prestack.dgPoints _).ι ≫ fst _ _),
        homMk e.toTruncated ≫ homMk ((component H u₀ u₁ onePoint).map
            (Prestack.Hom.points (Prestack.fibreProduct.snd s g))).toTruncated =
          homMk j.toTruncated ≫ homMk P.lU.modelEdge.toTruncated ≫ homMk b.toTruncated ∧
        ∀ T : SmallIndex.{u}, Function.Bijective ((indexFunctor
          ((Prestack.fibreProduct s g).proj ≫ animatedAlgebras.piZero k)).map
            (homMk (component H u₀ u₁ (nerveEquiv.symm T)).toTruncated)).hom := by
  obtain ⟨z, e₀, R, φ, hini, hz, hφ, hφs, hφk⟩ := P.exists_initialPoint hpush
  obtain ⟨LY, hLY, hY, htuple, hdesc⟩ := tuplePower.exists_isLevelDiagram_descends z
    fun T => (Prestack.fibreProduct s g).exists_isStronglyInitial_tuple hz T
  subst hLY
  obtain ⟨v, hv, hvz, hve⟩ := underObjects.exists_isStronglyInitial_pointFibreProduct hini
  obtain ⟨γ, j, b, hj, hb, hγ, hγs, hγk⟩ := P.exists_classes hΦ'₁ hΦ'
  obtain ⟨r, hr, hrk⟩ := P.exists_surjective_ker_ySnd hΦ'₁
  have : IsNoetherianRing (P.lU.algebras.obj singleton) := P.isNoetherianRing_algebras
  let e := e₀.ofEq P.lU.L_one.symm rfl
  obtain ⟨hex, huniq⟩ := pointFibreProduct.universal_of_eq
    (Prestack.Hom.points (Prestack.fibreProduct.snd s g)) P.lU.L_one hv hvz e hve.symm
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq (γ.app singleton)
  obtain ⟨E, hE⟩ := hex _ d
  obtain ⟨H, u₀, u₁, hH⟩ := hY.exists_transformation (P.y ≫ (Prestack.dgPoints _).ι ≫ fst _ _) E
  have he := (congrArg (homMk e.toTruncated ≫ ·)
    (congrArg (fun c => (hoFunctor.map
      (Prestack.Hom.points (Prestack.fibreProduct.snd s g))).toFunctor.map c) hH)).trans
        (hE.trans hd)
  have he' := comp_eq_comp_of_ofEq P.lU.L_one.symm e₀ _ j _ b (he.trans hγ)
  have hse : Sends e φ := by
    have key : ∀ {a a' c : U.points _⦋0⦌} (ha : a = a') (E : Edge a c),
        Sends E φ → Sends (E.ofEq ha rfl) φ := by
      rintro a _ c rfl E h
      exact h
    exact key _ _ hφ
  have hpt := bijective_map_of_sends (Prestack.fibreProduct.snd s g) e
    (component H u₀ u₁ onePoint) hse hφs rfl r hr (hφk.trans hrk.symm) (he.symm ▸ hγs singleton)
  exact ⟨LY, e₀, j, b, hini, hz, htuple, hdesc, hj, hb, H, u₀, u₁, he',
    bijective_component_of_levels_of_eq (Prestack.fibreProduct.snd s g) P.lU.isLevel hY e hex
      huniq (Z := P.ySnd) (by rw [ProductLevels.ySnd]; simp only [Category.assoc]) γ hγs hγk H u₀
      u₁ he hpt⟩

end DerivedGeometry.SupportConditions
