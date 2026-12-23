import Canon.Lemmas.InfinityCat.CatElements.ApexRetraction
import Canon.Lemmas.InfinityCat.CatElements.ClassifiedUnique
import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Canon.Lemmas.InfinityCat.LocalizationProducts
import Canon.Lemmas.InfinityCat.RelativeNerveConeAdjoint
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance
import Canon.Lemmas.InfinityCat.Straightening.Extension
import Canon.Lemmas.InfinityCat.Straightening.Point

/-!
# Endomorphisms of cones of infinity-categories

An endomorphism of the apex of a cone of infinity-categories that fixes a retraction of the
elements onto the apex, on the elements of the diagram, comes from a transformation of the cone
to itself whose components at the vertices of the diagram are identities up to equivalence: the
cylinder of the retraction over the base receives two maps from the elements, one of them an
equivalence.

## Main results

* `FieldTheoryResults.SurfaceTFT.exists_endomorphismTransformation`: the transformation.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits
open InfinityCat InfinityCat.LeftStraighten InfinityCat.Straightening

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

section Cylinder

variable {T X Y : SSet.{u}} (R : X ⟶ Y) {τ : T ⟶ Δ[1]} {p : X ⟶ T}

/-- A map out of a simplicial set over `T`, as a map of families to the constant family. -/
def topHom (p : X ⟶ T) (S : X ⟶ Y) :
    Family.Hom (Family.ofMap p) (Family.ofMap (snd Y T)) where
  app {d} b v := ⟨(S.app d v.1, b), rfl⟩
  app_act θ h v := Subtype.ext (Prod.ext (NatTrans.naturality_apply S θ v.1) h.symm)

/-- Over the part over `0`, the map of families of `R`. -/
def zeroTop (τ : T ⟶ Δ[1]) (p : X ⟶ T) :
    Family.Hom ((Family.ofMap p).pull (Family.zeroPart τ).ι)
      ((Family.ofMap (snd Y T)).pull (Family.zeroPart τ).ι) where
  app w v := (topHom p R).app w.1 v
  app_act θ h v := (topHom p R).app_act θ (congrArg Subtype.val h) v

/-- The cylinder of `R` over the part over `0`. -/
abbrev retractCylinder (τ : T ⟶ Δ[1]) (p : X ⟶ T) : Family T := Family.cylinder (zeroTop R τ p)

variable {R} {S : X ⟶ Y}
  (hS : ∀ {d} (x : X.obj d), p.app d x ∈ (Family.zeroPart τ).obj d → S.app d x = R.app d x)

/-- The map of families to the cylinder given by a map that agrees with `R` over `0`. -/
def cylinderHom : Family.Hom (Family.ofMap p) (retractCylinder R τ p) :=
  Family.cylinderLift (zeroTop R τ p) (topHom p S)
    { app := fun _ v => v, app_act := fun _ _ _ => rfl } fun {d} w v =>
      Subtype.ext (Prod.ext (hS v.1 (by rw [v.2]; exact w.2)).symm rfl)

/-- The map to the cylinder. -/
def toRetractCylinder : X ⟶ (retractCylinder R τ p).total :=
  (Family.ofMapIso p).inv ≫ (cylinderHom hS).totalMap

theorem toRetractCylinder_proj : toRetractCylinder hS ≫ (retractCylinder R τ p).proj = p :=
  rfl

variable (R τ p) in
/-- Reading the value in the constant family. -/
def readCylinder : (retractCylinder R τ p).total ⟶ Y :=
  (Family.cylinderToTarget (zeroTop R τ p)).totalMap ≫ (Family.ofMapIso (snd Y T)).hom ≫ fst Y T

/-- Over `0` all these maps agree. -/
theorem comp_toRetractCylinder_eq {A : SSet.{u}} (i : A ⟶ X)
    (hi : ∀ {d} (a : A.obj d), p.app d (i.app d a) ∈ (Family.zeroPart τ).obj d)
    {S' : X ⟶ Y}
    (hS' : ∀ {d} (x : X.obj d), p.app d x ∈ (Family.zeroPart τ).obj d → S'.app d x = R.app d x) :
    i ≫ toRetractCylinder hS = i ≫ toRetractCylinder hS' := by
  ext d a
  refine Family.cylinder_total_ext rfl ?_ fun _ _ _ => rfl
  exact ((Family.ofMap (snd Y T)).transport_self rfl _).trans
    (Subtype.ext (Prod.ext ((hS _ (hi a)).trans (hS' _ (hi a)).symm) rfl))

/-- A transformation that inverts edges gives coCartesian edges of the cylinder. -/
theorem isCoCartesianEdge_toRetractCylinder [Quasicategory Y]
    {c : X _⦋1⦌} (hc : IsCoCartesianEdge p c) (hSc : Y.IsInvertibleEdge (S.app _ c)) :
    IsCoCartesianEdge (retractCylinder R τ p).proj ((toRetractCylinder hS).app _ c) := by
  have sq : IsPullback (Family.ofMapIso p).hom (Family.ofMap p).proj p (𝟙 T) :=
    IsPullback.of_horiz_isIso ⟨(Family.ofMapIso_hom_comp p).trans (Category.comp_id _).symm⟩
  have sqG : IsPullback (Family.ofMapIso (snd Y T)).hom (Family.ofMap (snd Y T)).proj (snd Y T)
      (𝟙 T) :=
    IsPullback.of_horiz_isIso ⟨(Family.ofMapIso_hom_comp _).trans (Category.comp_id _).symm⟩
  refine isCoCartesianEdge_cylinder_of
    (IsCoCartesianEdge.of_isPullback sqG (isCoCartesianEdge_snd_of_invertible hSc)) ?_
  rintro ⟨w, v⟩ ha
  refine IsCoCartesianEdge.of_isPullback (isPullback_pullMap (Family.ofMap p) _)
    (IsCoCartesianEdge.of_isPullback sq ?_)
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 ha
  change w.1 = p.app _ c at h₁
  have key : ∀ (z : T _⦋1⦌) (v' : (retractCylinder R τ p).Fibre z) (hz : w.1 = z),
      HEq v v' → ∀ θ hθ, (v.base θ w hθ).1 = (v'.base θ w (hz ▸ hθ)).1 := by
    rintro _ v' rfl hv θ hθ
    rw [eq_of_heq hv]
  change IsCoCartesianEdge p (v.base (𝟙 _) w _).1
  refine cast (congrArg (IsCoCartesianEdge p) (key (p.app _ c) _ h₁ h₂ (𝟙 _) _).symm) ?_
  change IsCoCartesianEdge p (X.map (𝟙 _) c)
  rwa [Functor.map_id_apply]

/-- The values of a map of families over the constant simplices at a vertex give an equivalence of
the fibres. -/
theorem isEquivalence_fibreMap_toRetractCylinder_zero [Quasicategory T]
    (hp : IsCoCartesianFibration p) {s : T _⦋0⦌} (hs : s ∈ (Family.zeroPart τ).obj (op ⦋0⦌)) :
    IsEquivalence (fibreMap (toRetractCylinder hS) (toRetractCylinder_proj hS) s) := by
  have := hp.1
  have : Quasicategory (fibre p s : SSet.{u}) := quasicategory_fibre _ s
  have hb : ∀ {d} (w : (Family.zeroPart τ : SSet.{u}).obj d),
      Function.Bijective ((cylinderHom hS).app w.1) := fun {d} w => by
    have e : ∀ v, ((Family.cylinderZeroIso (zeroTop R τ p)).equiv w)
        ((cylinderHom hS).app w.1 v) = v := fun v =>
      (Family.ofMap p).act_id (Functor.map_id_apply T d _) v
    refine ⟨fun v v' h => (e v).symm.trans
      ((congrArg ((Family.cylinderZeroIso (zeroTop R τ p)).equiv w) h).trans (e v')), fun t => ?_⟩
    exact ⟨(Family.cylinderZeroIso (zeroTop R τ p)).equiv w t,
      ((Family.cylinderZeroIso (zeroTop R τ p)).equiv w).injective (e _)⟩
  have hw : ∀ d : SimplexCategoryᵒᵖ,
      Family.constSimplex s d ∈ (Family.zeroPart τ).obj d := fun d =>
    (Family.zeroPart τ).map _ hs
  have : IsIso (fibreMap (toRetractCylinder hS) (toRetractCylinder_proj hS) s) := by
    rw [NatTrans.isIso_iff_isIso_app]
    refine fun d => (isIso_iff_bijective _).2 ⟨fun x x' h => Subtype.ext ?_, fun ⟨t, ht⟩ => ?_⟩
    · have hpx : ∀ y : (fibre p s : SSet.{u}).obj d, p.app d y.1 = Family.constSimplex s d :=
        fun y => eq_of_mem_ofSimplex_vertex s y.2
            ((Subcomplex.mem_ofSimplex_obj_iff s _).2 ⟨_, rfl⟩)
      have h' := Sigma.mk.inj_iff.1 (congrArg Subtype.val h)
      have key : ∀ (b b' : T.obj d) (_ : b = b') (_ : b ∈ (Family.zeroPart τ).obj d)
          (v : (Family.ofMap p).Fibre b) (v' : (Family.ofMap p).Fibre b'),
          HEq ((cylinderHom hS).app b v) ((cylinderHom hS).app b' v') → v.1 = v'.1 := by
        rintro b _ rfl hb' v v' hv
        rw [(hb ⟨b, hb'⟩).1 (eq_of_heq hv)]
      exact key _ _ h'.1 (show p.app d x.1 ∈ _ from (hpx x).symm ▸ hw d) ⟨x.1, rfl⟩ ⟨x'.1, rfl⟩ h'.2
    · obtain ⟨b, v⟩ := t
      have hb' : b = Family.constSimplex s d :=
        eq_of_mem_ofSimplex_vertex s ht ((Subcomplex.mem_ofSimplex_obj_iff s _).2 ⟨_, rfl⟩)
      subst hb'
      obtain ⟨y, hy⟩ := (hb ⟨_, hw d⟩).2 v
      have hy' : y.1 ∈ (fibre p s).obj d := mem_fibre_of_app_eq _ y.2
      refine ⟨⟨y.1, hy'⟩, Subtype.ext ?_⟩
      have key : ∀ (b : T.obj d) (y' : (Family.ofMap p).Fibre b),
          (⟨p.app d y'.1, (cylinderHom hS).app _ ⟨y'.1, rfl⟩⟩ :
            (retractCylinder R τ p).total.obj d) = ⟨b, (cylinderHom hS).app b y'⟩ := by
        rintro _ ⟨x, rfl⟩
        rfl
      exact (key _ y).trans (congrArg (Sigma.mk _) hy)
  exact isEquivalence_of_isIso _

/-- At a vertex over `1` the fibre of the cylinder is `Y`. -/
theorem isIso_fibre_readCylinder {s : T _⦋0⦌}
    (hs : ∀ d, stdSimplex.asOrderHom (τ.app d (Family.constSimplex s d)) 0 ≠ 0) :
    IsIso ((fibre (retractCylinder R τ p).proj s).ι ≫ readCylinder R τ p) := by
  rw [NatTrans.isIso_iff_isIso_app]
  refine fun d => (isIso_iff_bijective _).2 ?_
  have hconst : ∀ t : (fibre (retractCylinder R τ p).proj s : SSet.{u}).obj d,
      t.1.1 = Family.constSimplex s d :=
    fun t => eq_of_mem_ofSimplex_vertex s t.2 ((Subcomplex.mem_ofSimplex_obj_iff s _).2 ⟨_, rfl⟩)
  have hbij := Family.cylinderTargetBijective (zeroTop R τ p) _ (hs d)
  refine ⟨?_, fun y => ?_⟩
  · rintro ⟨⟨b, v⟩, hv⟩ ⟨⟨b', v'⟩, hv'⟩ h
    obtain rfl : b = Family.constSimplex s d := hconst ⟨_, hv⟩
    obtain rfl : b' = Family.constSimplex s d := hconst ⟨_, hv'⟩
    refine Subtype.ext (congrArg (Sigma.mk _) (hbij.1 (Subtype.ext (Prod.ext h ?_))))
    exact v.top.2.trans v'.top.2.symm
  · obtain ⟨v, hv⟩ := hbij.2 ⟨(y, Family.constSimplex s d), rfl⟩
    refine ⟨⟨⟨Family.constSimplex s d, v⟩, mem_fibre_of_app_eq _ rfl⟩, ?_⟩
    exact congrArg (fun z => z.1.1) hv

end Cylinder

/-! ### The transformation -/

section Cone

variable {K : Type u} [Category.{0} K]
  {q : SSet.uliftFunctor.{u + 1, u}.obj (nerve (Join K (Fin 1))) ⟶ CatInfty.{u}}

/-- The vertex of the interval of an object of the cone. -/
def markObj (z : Join K (Fin 1)) : Fin 2 :=
  match z with
  | Join.left _a => 0
  | Join.right _b => 1

theorem markObj_le {x y : Join K (Fin 1)} (g : x ⟶ y) : markObj x ≤ markObj y := by
  rcases x with a | b <;> rcases y with a' | b'
  · exact le_rfl
  · exact Fin.zero_le _
  · exact nomatch g
  · exact le_rfl

/-- The map of the cone to the interval that marks the apex. -/
def coneMark (K : Type u) [Category.{0} K] : nerve (Join K (Fin 1)) ⟶ Δ[1] where
  app _ := ↾fun x => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => markObj ((x : ComposableArrows (Join K (Fin 1)) _).obj i), fun _ _ hij =>
      markObj_le ((x : ComposableArrows (Join K (Fin 1)) _).map (homOfLE hij))⟩)
  naturality _ _ _ := rfl

theorem coneMark_inclLeft_mem {d : SimplexCategoryᵒᵖ} (y : (nerve K).obj d) :
    (nerveMap (Join.inclLeft K (Fin 1))).app d y ∈ (Family.zeroPart (coneMark K)).obj d :=
  fun _ => rfl

/-- A chain over `0` comes from the diagram. -/
theorem exists_inclLeft_eq_of_mem {d : SimplexCategoryᵒᵖ} {x : (nerve (Join K (Fin 1))).obj d}
    (hx : x ∈ (Family.zeroPart (coneMark K)).obj d) :
    ∃ y, (nerveMap (Join.inclLeft K (Fin 1))).app d y = x := by
  refine NerveCone.exists_comp_inclLeft_eq (r := 0) x fun i => ?_
  rcases hi : (x : ComposableArrows (Join K (Fin 1)) _).obj i with a | b
  · exact ⟨a, rfl⟩
  · have h := hx i
    change markObj ((x : ComposableArrows (Join K (Fin 1)) _).obj i) = 0 at h
    rw [hi] at h
    exact absurd (show (1 : Fin 2) = 0 from h) (by decide)

variable (q) in
/-- The elements of the diagram of a cone in those of the cone. -/
abbrev leftPull : catElements (SSet.uliftFunctor.{u + 1, u}.map
    (nerveMap (Join.inclLeft K (Fin 1))) ≫ q) ⟶ catElements q :=
  elementsPull CatObj.forget (nerveMap (Join.inclLeft K (Fin 1))) q

theorem mono_leftPull : Mono (leftPull q) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2 ?_
  intro x y h
  obtain ⟨a, v⟩ := x
  obtain ⟨a', v'⟩ := y
  obtain rfl : a = a' := NerveCone.comp_inclLeft_injective (r := 0) (congrArg (·.1) h)
  injection h with h₁ h₂
  obtain rfl : v = v' := h₂
  rfl

theorem exists_leftPull_eq_of_mem {d : SimplexCategoryᵒᵖ} {x : (catElements q).obj d}
    (hx : (catElements.proj q).app d x ∈ (Family.zeroPart (coneMark K)).obj d) :
    ∃ y, (leftPull q).app d y = x := by
  obtain ⟨a, ha⟩ := exists_inclLeft_eq_of_mem hx
  obtain ⟨b, v⟩ := x
  change _ = b at ha
  subst ha
  exact ⟨⟨a, v⟩, rfl⟩

variable {X : SSet.{u}} [Quasicategory X] {R : catElements q ⟶ X}

/-- A map equivalent to `R` on the diagram is equivalent to one that agrees with `R` there. -/
theorem exists_agreeing {S : catElements q ⟶ X}
    (h : AreNaturallyEquivalent (leftPull q ≫ S) (leftPull q ≫ R)) :
    ∃ R', leftPull q ≫ R' = leftPull q ≫ R ∧ AreNaturallyEquivalent S R' := by
  have := mono_leftPull (q := q)
  have hpt := isCoCartesianFibration_toPoint X
  have := hpt.1
  obtain ⟨g, h₀, h₁, hg⟩ := h
  have hv : IsVerticalHomotopy (stdSimplex.isTerminalObj₀.from X)
      (leftPull q ≫ S ≫ stdSimplex.isTerminalObj₀.from X) g :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _,
        fun k => isCoCartesianEdge_of_invertible ((isInvertibleEdge_iff_edge _).1 (hg k))⟩
  obtain ⟨G, hG, hGg, hG₀⟩ := IsVerticalHomotopy.extend_zero hpt (leftPull q) S g hv h₀
  refine ⟨ι₁ ≫ G, ?_, ⟨G, hG₀, rfl,
    CatTransfer.isInvertibleTransformation_of_isVerticalHomotopy hG⟩⟩
  rw [← ι₁_comp_assoc, hGg, h₁]

variable (hR : InvertsTransport q R)
  (hRe : InfinityCat.IsEquivalence
    (catElements.inclusion q (nerveEquiv.symm (Join.right (0 : Fin 1))) ≫ R))
  (ψ : X ⟶ X) (hψ : AreNaturallyEquivalent (leftPull q ≫ R ≫ ψ) (leftPull q ≫ R))

include hR hRe hψ

/-- **An endomorphism of the apex that fixes the retraction on the diagram comes from a
transformation of the cone to itself that is the identity on the diagram.** -/
theorem exists_endomorphismTransformation :
    ∃ H : SSet.uliftFunctor.{u + 1, u}.obj (nerve (Join K (Fin 1))) ⊗ Δ[1] ⟶ CatInfty.{u},
      ι₀ ≫ H = q ∧ ι₁ ≫ H = q ∧
      (∀ (k : (nerve K) _⦋0⦌)
        (e : Edge (q.app _ ⟨(nerveMap (Join.inclLeft K (Fin 1))).app _ k⟩)
          (q.app _ ⟨(nerveMap (Join.inclLeft K (Fin 1))).app _ k⟩)),
        e.edge = SSet.yonedaEquiv (lift (SSet.const
          (⟨(nerveMap (Join.inclLeft K (Fin 1))).app _ k⟩ :
            (SSet.uliftFunctor.{u + 1, u}.obj (nerve (Join K (Fin 1)))) _⦋0⦌)) (𝟙 Δ[1]) ≫ H) →
        AreNaturallyEquivalent (CatInfty.functor e).hom (𝟙 _)) ∧
      ∀ e : Edge (q.app _ ⟨nerveEquiv.symm (Join.right (0 : Fin 1))⟩)
          (q.app _ ⟨nerveEquiv.symm (Join.right (0 : Fin 1))⟩),
        e.edge = SSet.yonedaEquiv (lift (SSet.const
          (⟨nerveEquiv.symm (Join.right (0 : Fin 1))⟩ :
            (SSet.uliftFunctor.{u + 1, u}.obj (nerve (Join K (Fin 1)))) _⦋0⦌)) (𝟙 Δ[1]) ≫ H) →
        AreNaturallyEquivalent
          ((CatInfty.functor e).hom ≫
            catElements.inclusion q (nerveEquiv.symm (Join.right (0 : Fin 1))) ≫ R)
          (catElements.inclusion q (nerveEquiv.symm (Join.right (0 : Fin 1))) ≫ R ≫ ψ) := by
  obtain ⟨R', hR'eq, hR'⟩ := exists_agreeing (S := R ≫ ψ) hψ
  let τ := coneMark K
  let p := catElements.proj q
  have hp : IsCoCartesianFibration p := isCoCartesianFibration_catElementsProj q
  have hagree : ∀ {d} (x : (catElements q).obj d),
      p.app d x ∈ (Family.zeroPart τ).obj d → R'.app d x = R.app d x := fun {d} x hx => by
    obtain ⟨y, rfl⟩ := exists_leftPull_eq_of_mem hx
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hR'eq d) y
  have hself : ∀ {d} (x : (catElements q).obj d),
      p.app d x ∈ (Family.zeroPart τ).obj d → R.app d x = R.app d x := fun _ _ => rfl
  let θ := toRetractCylinder (R := R) (τ := τ) (p := p) hself
  let θ' := toRetractCylinder (R := R) (τ := τ) (p := p) hagree
  let M := retractCylinder R τ p
  have hR'inv : ∀ c, IsCoCartesianEdge p c → X.IsInvertibleEdge (R'.app _ c) := fun c hc => by
    obtain ⟨G, hG₀, hG₁, hG⟩ := hR'
    have hc' := LocalizationExistence.isInvertibleEdge_app ψ
      (hR c ((isCoCartesianEdge_iff_isTransportEdge q).1 hc))
    exact invertsEdges_congr (S := fun e => e = c)
      (areNaturallyEquivalent_iff_natEquiv.1 ⟨G, hG₀, hG₁, hG⟩) (fun e he => he ▸ hc') c rfl
  have hθc : ∀ c, IsCoCartesianEdge p c → IsCoCartesianEdge M.proj (θ.app _ c) := fun c hc =>
    isCoCartesianEdge_toRetractCylinder _ hc
      (hR c ((isCoCartesianEdge_iff_isTransportEdge q).1 hc))
  have hθ'c : ∀ c, IsCoCartesianEdge p c → IsCoCartesianEdge M.proj (θ'.app _ c) := fun c hc =>
    isCoCartesianEdge_toRetractCylinder _ hc (hR'inv c hc)
  have hF : IsCoCartesianFamily ((Family.ofMap p).pull (Family.zeroPart τ).ι) :=
    (isCoCartesianFamily_ofMap hp).pull _
  have hM : IsCoCartesianFibration M.proj := by
    refine isCoCartesianFamily_cylinder hF
      (isCoCartesianFamily_ofMap (isCoCartesianFibration_snd X _)) fun a ha => ?_
    have sqp : IsPullback (Family.ofMapIso p).hom (Family.ofMap p).proj p (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨(Family.ofMapIso_hom_comp p).trans (Category.comp_id _).symm⟩
    have sqG : IsPullback (Family.ofMapIso (snd X (nerve (Join K (Fin 1))))).hom
        (Family.ofMap (snd X (nerve (Join K (Fin 1))))).proj (snd X _) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨(Family.ofMapIso_hom_comp _).trans (Category.comp_id _).symm⟩
    have ha' := (isCoCartesianEdge_app_iff_of_isPullback hp sqp _).2
      ((isCoCartesianEdge_app_iff_of_isPullback (isCoCartesianFamily_ofMap hp)
        (isPullback_pullMap _ _) a).2 ha)
    refine IsCoCartesianEdge.of_isPullback (isPullback_pullMap _ _)
      (IsCoCartesianEdge.of_isPullback sqG ?_)
    exact isCoCartesianEdge_snd_of_invertible
      (hR _ ((isCoCartesianEdge_iff_isTransportEdge q).1 ha'))
  have hθe : IsEquivalenceOver p M.proj θ := by
    refine isEquivalenceOver_of_fibreMap hM hp (toRetractCylinder_proj hself) hθc fun s => ?_
    rcases hs : nerveEquiv s with a | b
    · refine isEquivalence_fibreMap_toRetractCylinder_zero _ hp fun i => ?_
      obtain rfl : s = nerveEquiv.symm (Join.left a) :=
        (Equiv.eq_symm_apply nerveEquiv).2 hs
      rfl
    · obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : s = nerveEquiv.symm (Join.right (0 : Fin 1)) :=
        (Equiv.eq_symm_apply nerveEquiv).2 hs
      have := isIso_fibre_readCylinder (R := R) (τ := τ) (p := p)
        (s := nerveEquiv.symm (Join.right (0 : Fin 1)))
        fun _ h => Fin.zero_ne_one (show (0 : Fin 2) = 1 from h.symm)
      have := hM.1
      have : Quasicategory (fibre M.proj (nerveEquiv.symm (Join.right (0 : Fin 1))) : SSet.{u}) :=
        quasicategory_fibre _ _
      refine IsEquivalence.of_comp_right (isEquivalence_of_isIso
        ((fibre M.proj (nerveEquiv.symm (Join.right (0 : Fin 1)))).ι ≫ readCylinder R τ p)) ?_
      exact IsEquivalence.of_comp_left (isEquivalence_fibreInclusion q _) hRe
  have := hp.1
  obtain ⟨H, hH₀, hH₁, hH⟩ := exists_transformation_of_isClassifyingEquivalence
    (f := 𝟙 (catElements q)) (f' := θ)
    ⟨hp, CatTransfer.isEquivalenceOver_refl _⟩ ⟨hM, hθe⟩ θ' (toRetractCylinder_proj hagree) hθ'c
  refine ⟨H, hH₀, hH₁, fun k e he => ?_, fun e he => ?_⟩
  · let l := (nerveMap (Join.inclLeft K (Fin 1))).app _ k
    have heq : catElements.inclusion q l ≫ θ' = catElements.inclusion q l ≫ θ := by
      refine comp_toRetractCylinder_eq hagree _ (fun {d} a => ?_) hself
      exact (Family.zeroPart τ).map _ (coneMark_inclLeft_mem k)
    have h := hH l e he
    rw [Category.id_comp] at h
    have := hM.1
    have hfib : AreNaturallyEquivalent
        (elements.fibreInclusion CatObj.forget q l ≫ fibreMap θ (toRetractCylinder_proj hself) l)
        ((CatInfty.functor e).hom ≫ elements.fibreInclusion CatObj.forget q l ≫
          fibreMap θ (toRetractCylinder_proj hself) l) := by
      obtain ⟨G, hG₀, hG₁, hG, hGi⟩ := (heq ▸ h).exists_invertibleTransformation
      refine areNaturallyEquivalent_fibre (q := M.proj) G hG₀ hG₁ ?_ hGi
      refine hG.trans ((congrArg (fst _ _ ≫ ·) ?_).trans (comp_const _ _))
      rw [Category.assoc, toRetractCylinder_proj]
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fibre_ι_comp _ l)).trans
        (comp_const _ _))
    have : Quasicategory (CatInfty.obj (q.app _ ⟨l⟩)).obj := (CatInfty.obj _).property
    obtain ⟨hl, -, G', hG', -⟩ := (isEquivalence_fibreInclusion q l).comp
      (hθe.isEquivalence_fibreMap l)
    have h₁ := hG'.comp_left (CatInfty.functor e).hom
    have h₂ := hfib.comp_right G'
    replace h₁ := (congrArg (fun z => AreNaturallyEquivalent z _)
      (Category.comp_id (CatInfty.functor e).hom)).mp h₁
    exact h₁.trans (h₂.symm.trans hG'.symm)
  · let t : (nerve (Join K (Fin 1))) _⦋0⦌ := nerveEquiv.symm (Join.right (0 : Fin 1))
    have h := (hH t e he).areNaturallyEquivalent.comp_right (readCylinder R τ p)
    simp only [Category.assoc, Category.id_comp] at h
    exact h.symm.trans (hR'.symm.comp_left _)

end Cone

end FieldTheoryResults.SurfaceTFT

end
