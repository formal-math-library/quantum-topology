import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.PointwiseCounit
import Canon.Lemmas.DerivedGeometry.BaseChange.FibreProductExtensions
import Canon.Lemmas.DerivedGeometry.BaseChange.OpenSubprestack
import Canon.Lemmas.DerivedGeometry.ProperPushforward.Proofs.CounitComposite
import Canon.Lemmas.DerivedGeometry.QCohStable
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasCover
import Canon.Lemmas.InfinityCat.LeftFibrationWeakPushout
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# Pushforward from an affine, at initial points of opens

Let `g : U ⟶ Z` be a map from a prestack with an initial point to one with affine diagonal, let `z`
be initial among the dg points of `Z` in an upward closed set and `x` initial among those of `U`
over that set.  For any right adjoint `G` of pullback along `g` the homology of `G M` at `z` is that
of `M` at `x`, by transport along the one arrow `z ⟶ g x` and the counit.  The projection of the
path replacement of `g` is affine and a left fibration, so the statement holds for it, and the
inclusion of constant paths moves it to `g`.

## Main results

* `DerivedGeometry.Prestack.bijective_counitHomologyIn_of_initial`: the statement.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits
open InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace InfinityCat

/-- The classes from the image of an initial vertex of an upward closed set are unique. -/
theorem hom_eq_of_isStronglyInitial_fullSubcomplex {K : SSet.{u}} [Quasicategory K]
    {R : Set (K _⦋0⦌)} (hR : ∀ a b, Edge a b → a ∈ R → b ∈ R)
    {z : K _⦋0⦌} {hz : z ∈ (InfinityCat.fullSubcomplex K R).obj (op ⦋0⦌)}
    (hzi : IsStronglyInitial (X := (InfinityCat.fullSubcomplex K R : SSet.{u})) ⟨z, hz⟩) {a : K _⦋0⦌}
    (p q : hoObj z ⟶ hoObj a) : p = q := by
  have hι := leftFibrations_fullSubcomplex_ι R hR
  have := hι.innerFibration
  have : Quasicategory (InfinityCat.fullSubcomplex K R : SSet.{u}) :=
    SSet.quasicategory_of_innerFibration (InfinityCat.fullSubcomplex K R).ι
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq p
  obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq q
  obtain ⟨y, hy, d, hd⟩ := LeftClass.exists_edge_from hι
    (t := (⟨z, hz⟩ : (InfinityCat.fullSubcomplex K R : SSet.{u}) _⦋0⦌)) rfl e
  obtain ⟨y', hy', d', hd'⟩ := LeftClass.exists_edge_from hι
    (t := (⟨z, hz⟩ : (InfinityCat.fullSubcomplex K R : SSet.{u}) _⦋0⦌)) rfl e'
  subst hy
  obtain rfl : y = y' := Subtype.ext hy'.symm
  have h := congrArg (hoFunctor.map (InfinityCat.fullSubcomplex K R).ι).toFunctor.map
    (hzi.hom_eq (edgeClass d) (edgeClass d'))
  obtain rfl : d.map (InfinityCat.fullSubcomplex K R).ι = e := Edge.ext hd
  obtain rfl : d'.map (InfinityCat.fullSubcomplex K R).ι = e' := Edge.ext hd'
  exact (Truncated.mapHomotopyCategory_homMk _ _).symm.trans
    (h.trans (Truncated.mapHomotopyCategory_homMk _ _))

end InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {U Z : Prestack k} (g : U ⟶ Z)
  (hT : InfinityCat.IsEquivalence (toAnimated k)) (hdiag : HasAffineDiagonal Z.proj)
  (hU : ∃ o : U.points _⦋0⦌, IsStronglyInitial o)

include hT hdiag hU in
/-- The projection of the path replacement of a map from an affine is affine on dg points. -/
theorem isAffineMorphism_pathReplacement_proj :
    IsAffineMorphism (dgPointsMap (pathReplacement.proj g)) := by
  have := animatedAlgebras.quasicategory k
  have hq : ∀ V : Prestack k, Quasicategory V.points := fun V => by
    have := V.property.innerFibration
    exact SSet.quasicategory_of_innerFibration V.proj
  have := hq U
  have := hq (pathReplacement g)
  refine isAffineMorphism_dgPointsMap_of_isStronglyInitial hT hdiag _
    (pathReplacement.leftFibrations_dgPoints g) ?_
  exact (exists_isStronglyInitial_iff_of_isEquivalence (isEquivalence_of_trivialFibration
    (Hom.points (fibreProduct.snd (𝟙 Z) g)) fun _ => by
      exact (InfinityCat.pathFibreProduct.trivialFibrations_snd_id g.hom Z.property _
        (MorphismProperty.monomorphisms.infer_property _)))).2 hU

include hT hdiag hU in
/-- **Pushforward from an affine, at initial points.** -/
theorem bijective_counitHomologyIn_of_initial
    {R : Set ((dgPoints Z : SSet.{u + 1}) _⦋0⦌)} (hR : ∀ a b, Edge a b → a ∈ R → b ∈ R)
    {z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
    {hz : z ∈ (InfinityCat.fullSubcomplex (dgPoints Z : SSet.{u + 1}) R).obj (op ⦋0⦌)}
    (hzi : IsStronglyInitial (X := (InfinityCat.fullSubcomplex (dgPoints Z : SSet.{u + 1}) R : SSet.{u + 1}))
      ⟨z, hz⟩)
    {x : (dgPoints U : SSet.{u + 1}) _⦋0⦌}
    {hx : x ∈ (InfinityCat.fullSubcomplex (dgPoints U : SSet.{u + 1})
      {v | (dgPointsMap g).app _ v ∈ R}).obj (op ⦋0⦌)}
    (hxi : IsStronglyInitial (X := (InfinityCat.fullSubcomplex (dgPoints U : SSet.{u + 1})
      {v | (dgPointsMap g).app _ v ∈ R} : SSet.{u + 1})) ⟨x, hx⟩)
    {G : ((SSet.truncation 2).obj (QCoh U : SSet.{u + 1})).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (QCoh Z : SSet.{u + 1})).HomotopyCategory}
    (adj : mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback g)) ⊣ G)
    (c : HomotopyCategory.mk (V := (SSet.truncation 2).obj (dgPoints Z : SSet.{u + 1})) z ⟶
      HomotopyCategory.mk ((dgPointsMap g).app _ x))
    (n : ℤ) (M : ((SSet.truncation 2).obj (QCoh U : SSet.{u + 1})).HomotopyCategory) :
    Function.Bijective ((counitHomologyIn g G adj.counit n c).app M).map := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have := hM.1
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have : Quasicategory (moduleFamily k) :=
    SSet.quasicategory_of_innerFibration (moduleFamilyProj k)
  let W := pathReplacement g
  let π := pathReplacement.proj g
  let i := pathReplacement.incl g
  let s := fibreProduct.snd (𝟙 Z) g
  have := quasicategory_dgPoints Z
  have := quasicategory_dgPoints U
  have := quasicategory_dgPoints W
  have hπ : leftFibrations (dgPointsMap π) := pathReplacement.leftFibrations_dgPoints g
  have haff : IsAffineMorphism (dgPointsMap π) :=
    isAffineMorphism_pathReplacement_proj g hT hdiag hU
  obtain ⟨hZs, -, -⟩ := qcoh_stable_cocomplete hM exists_isPresentable_moduleCategory
    (fun R => StableSheaves.isStableCategory_moduleCategory R) exists_adjunction_baseChange Z
  obtain ⟨hWs, -, -⟩ := qcoh_stable_cocomplete hM exists_isPresentable_moduleCategory
    (fun R => StableSheaves.isStableCategory_moduleCategory R) exists_adjunction_baseChange W
  obtain ⟨Gπ, adjπ, -⟩ := exists_affinePushforward π hπ haff hZs.quasicategory hWs.quasicategory
  -- the maps of points, on classes
  let fπ := mapHomotopyCategory ((SSet.truncation 2).map (dgPointsMap π))
  let fs := mapHomotopyCategory ((SSet.truncation 2).map (dgPointsMap s))
  have : fs.IsEquivalence := InfinityCat.isEquivalence_hoFunctor_map
    (isEquivalence_of_trivialFibration _ fun _ =>
      pathReplacement.trivialFibrations_dgPointsMap_snd g _
        (MorphismProperty.monomorphisms.infer_property _))
  have hsi : ∀ v : (dgPoints U : SSet.{u + 1}) _⦋0⦌, (dgPointsMap s).app (op ⦋0⦌) ((dgPointsMap i).app _ v) = v := fun v => by
    rw [← NatTrans.comp_app_apply, pathReplacement.dgPointsMap_incl_snd]
    rfl
  have hπi : ∀ v : (dgPoints U : SSet.{u + 1}) _⦋0⦌,
      (dgPointsMap π).app (op ⦋0⦌) ((dgPointsMap i).app _ v) = (dgPointsMap g).app _ v :=
    fun v => by rw [← NatTrans.comp_app_apply, ← dgPointsMap_comp, pathReplacement.incl_proj]
  have huz : ∀ {a : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
      (p q : hoObj z ⟶ hoObj a), p = q := hom_eq_of_isStronglyInitial_fullSubcomplex hR hzi
  have hS : ∀ a b, Edge a b → a ∈ {v | (dgPointsMap g).app _ v ∈ R} →
      b ∈ {v | (dgPointsMap g).app _ v ∈ R} := fun a b e h => hR _ _ (e.map (dgPointsMap g)) h
  have hux : ∀ (p q : hoObj x ⟶ hoObj x), p = q := hom_eq_of_isStronglyInitial_fullSubcomplex hS hxi
  -- the point of the slice over the constant path at `x`
  obtain ⟨e₀, he₀⟩ := TwoCells.exists_homMk_eq c
  obtain ⟨σ, hσ, -⟩ := exists_slicePointEdge_eq e₀
  let v : (Limits.pullback (dgPointsMap π) (altSlice.forget (SSet.const z : Δ[0] ⟶ _))) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.const ((dgPointsMap i).app _ x)) (SSet.const σ)
      (by rw [SSet.const_comp, SSet.const_comp, hπi, hσ]; rfl))
  have hv : (Limits.pullback.fst (dgPointsMap π) (altSlice.forget _)).app _ v =
      (dgPointsMap i).app _ x := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  obtain ⟨w, hw⟩ := (exists_isStronglyInitial_pointFibreProduct_iff (dgPointsMap π) z).1 (haff z)
  let wf := (Limits.pullback.fst (dgPointsMap π) (altSlice.forget _)).app _ w
  obtain ⟨E⟩ := hw.nonempty_edge v
  let qW : HomotopyCategory.mk (V := (SSet.truncation 2).obj (dgPoints W : SSet.{u + 1})) wf ⟶
      HomotopyCategory.mk ((dgPointsMap i).app _ x) :=
    HomotopyCategory.homMk ((E.map (Limits.pullback.fst _ _)).ofEq rfl hv).toTruncated
  -- an arrow back
  let θ : HomotopyCategory.mk (V := (SSet.truncation 2).obj (dgPoints W : SSet.{u + 1})) wf ⟶
      HomotopyCategory.mk ((dgPointsMap i).app _ ((dgPointsMap s).app _ wf)) :=
    fs.preimage (eqToHom (congrArg (HomotopyCategory.mk (V := (SSet.truncation 2).obj (dgPoints U : SSet.{u + 1}))) (hsi _)).symm)
  have hmem : (dgPointsMap g).app _ ((dgPointsMap s).app _ wf) ∈ R := by
    obtain ⟨eθ, -⟩ := TwoCells.exists_homMk_eq θ
    have hπw : (dgPointsMap π).app _ wf ∈ R :=
      hR _ _ (sliceArrow π w) ((vertex_mem_fullSubcomplex_iff _).1 hz)
    exact hπi ((dgPointsMap s).app _ wf) ▸ hR _ _ ((eθ : Edge _ _).map (dgPointsMap π)) hπw
  obtain ⟨d⟩ := hxi.nonempty_edge
    ⟨(dgPointsMap s).app _ wf, (vertex_mem_fullSubcomplex_iff _).2 hmem⟩
  let pW : HomotopyCategory.mk (V := (SSet.truncation 2).obj (dgPoints W : SSet.{u + 1}))
      ((dgPointsMap i).app _ x) ⟶ HomotopyCategory.mk wf :=
    fs.preimage (eqToHom (congrArg (HomotopyCategory.mk (V := (SSet.truncation 2).obj (dgPoints U : SSet.{u + 1}))) (hsi x)) ≫
      HomotopyCategory.homMk (d.map (InfinityCat.fullSubcomplex _ _).ι).toTruncated)
  have hpq : pW ≫ qW = 𝟙 _ := fs.map_injective <| by
    have key : ∀ {a b : HomotopyCategory ((SSet.truncation 2).obj (dgPoints U : SSet.{u + 1}))}
        (_ : a = b) (_ : ∀ p q : b ⟶ b, p = q) (p q : a ⟶ a), p = q := by
      rintro a b rfl h p q
      exact h p q
    exact key (congrArg (HomotopyCategory.mk (V := (SSet.truncation 2).obj (dgPoints U : SSet.{u + 1}))) (hsi x)) hux _ _
  -- the counits of the two points
  let Gπ' := HoCat.functor Gπ
  let εc := counitTransformation π adjπ
  let cv : HomotopyCategory.mk (V := (SSet.truncation 2).obj (dgPoints Z : SSet.{u + 1})) z ⟶
      HomotopyCategory.mk ((dgPointsMap π).app _ ((dgPointsMap i).app _ x)) :=
    c ≫ eqToHom (congrArg (HomotopyCategory.mk (V := (SSet.truncation 2).obj (dgPoints Z : SSet.{u + 1}))) (hπi x).symm)
  obtain ⟨Gi, ⟨adji⟩, hadji⟩ : ∃ (Gi : _ ⥤ _)
      (_ : Nonempty (mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback i)) ⊣ Gi)),
      Gi.IsEquivalence := by
    have : (mapHomotopyCategory
        ((SSet.truncation 2).map (underlyingPullback i))).IsEquivalence :=
      InfinityCat.isEquivalence_hoFunctor_map
        (pathReplacement.isEquivalence_underlyingPullback_incl g)
    exact ⟨_, ⟨(Functor.asEquivalence
      (mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback i)))).toAdjunction⟩,
      inferInstance⟩
  have : IsIso (adji.counit.app M) := inferInstance
  refine (bijective_counitHomologyIn_comp_iff i π (pathReplacement.incl_proj g) adj adji
    adjπ.homotopyCategoryAdjunction n c cv ?_ M).2 ?_
  · rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hw' := bijective_counitHomologyIn π hπ haff adjπ hw n (Gi.obj M)
  have hcomm : ∀ {y y' : (dgPoints W : SSet.{u + 1}) _⦋0⦌}
      (cy : HomotopyCategory.mk (V := (SSet.truncation 2).obj (dgPoints Z : SSet.{u + 1})) z ⟶
        HomotopyCategory.mk ((dgPointsMap π).app _ y))
      (cy' : HomotopyCategory.mk (V := (SSet.truncation 2).obj (dgPoints Z : SSet.{u + 1})) z ⟶
        HomotopyCategory.mk ((dgPointsMap π).app _ y'))
      (a : HomotopyCategory.mk (V := (SSet.truncation 2).obj (dgPoints W : SSet.{u + 1})) y ⟶
        HomotopyCategory.mk y'),
      (counitHomologyIn π Gπ' εc n cy').app (Gi.obj M) =
        (counitHomologyIn π Gπ' εc n cy).app (Gi.obj M) ≫
          (sheafHomologyIn n W).map (Prod.mkHom a (𝟙 (Gi.obj M))) := fun cy cy' a => by
    have h := counitHomologyIn_comm π Gπ' εc n cy cy' (𝟙 _) a (huz _ _) (Gi.obj M)
    exact (Category.id_comp _).symm.trans
      ((congrArg (· ≫ _) ((sheafHomologyIn n Z).map_id _).symm).trans h)
  let Hp := (sheafHomologyIn n W).map (Prod.mkHom pW (𝟙 (Gi.obj M)))
  let Hq := (sheafHomologyIn n W).map (Prod.mkHom qW (𝟙 (Gi.obj M)))
  have hid : Hp ≫ Hq = 𝟙 _ :=
    ((sheafHomologyIn n W).map_comp _ _).symm.trans ((congrArg (sheafHomologyIn n W).map
      (Prod.hom_ext hpq (Category.id_comp _))).trans ((sheafHomologyIn n W).map_id _))
  have h₁ := hcomm cv (sliceHom π w) pW
  rw [h₁] at hw'
  have hpinj : Function.Injective Hp.map :=
    Function.LeftInverse.injective (g := Hq.map) fun m =>
      congrArg (fun t => RingModule.Hom.map t m) hid
  have hw'' : Function.Bijective
      (Hp.map ∘ ((counitHomologyIn π Gπ' εc n cv).app (Gi.obj M)).map) := hw'
  exact (Function.Bijective.of_comp_iff' ⟨hpinj, hw''.2.of_comp⟩ _).1 hw''

end DerivedGeometry.Prestack

end
