import Canon.Lemmas.DerivedGeometry.AffineMorphism.SliceEdges
import Canon.Lemmas.DerivedGeometry.ModuleDescentPullback
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasVanishing
import Canon.Lemmas.DerivedGeometry.SmoothDescent.DegreeZeroPullbackOfHomology
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.SpecSheaves

/-!
# A sheaf has one degree-zero pullback

The homology in degree zero of the pullback of a quasi-coherent sheaf to a family of points is
determined by the sheaf: two descent data that are such a pullback are isomorphic.  After base
change to dg points both are the homology of the sheaf there, each member has a leg at a dg point
that carries an isomorphism of rings, and every point is equivalent to a dg point.

## Main results

* `DerivedGeometry.Prestack.nonempty_iso_of_isDegreeZeroPullback`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry

/-- A linear equivalence transported along bijective semilinear maps. -/
theorem exists_linearEquiv_of_bijective {R S M M' N N' : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [AddCommGroup M'] [AddCommGroup N] [AddCommGroup N'] [Module R M]
    [Module R M'] [Module S N] [Module S N'] {φ : R →+* S} {f : M →ₛₗ[φ] N} {f' : M' →ₛₗ[φ] N'}
    (hf : Function.Bijective f) (hf' : Function.Bijective f') (ψ : N ≃ₗ[S] N') :
    ∃ α : M ≃ₗ[R] M', ∀ m, f' (α m) = ψ (f m) := by
  let e := (Equiv.ofBijective f hf).trans (ψ.toEquiv.trans (Equiv.ofBijective f' hf').symm)
  have he : ∀ m, f' (e m) = ψ (f m) := fun m => (Equiv.ofBijective f' hf').apply_symm_apply _
  exact ⟨{ e with
    map_add' := fun m n => hf'.1 (by
      change f' (e (m + n)) = f' (e m + e n)
      rw [map_add f', he, he, he, map_add f, map_add ψ])
    map_smul' := fun r m => hf'.1 (by
      change f' (e (r • m)) = f' (r • e m)
      rw [f'.map_smulₛₗ, he, he, f.map_smulₛₗ, ψ.map_smul]) }, he⟩

/-- Additive equivalences with one module that are semilinear along the same elements differ by a
linear one. -/
theorem exists_linearEquiv_of_semilinear {Z S B V V' H : Type*} [CommRing S] [CommRing B]
    [AddCommGroup V] [Module S V] [AddCommGroup V'] [Module S V'] [AddCommGroup H] [Module B H]
    {s : Z → S} (hs : Function.Surjective s) {b : Z → B} {φ : V ≃+ H} {φ' : V' ≃+ H}
    (h : ∀ a m, φ (s a • m) = b a • φ m) (h' : ∀ a m, φ' (s a • m) = b a • φ' m) :
    ∃ ψ : V ≃ₗ[S] V', ∀ m, φ' (ψ m) = φ m := by
  refine ⟨{ φ.trans φ'.symm with map_smul' := fun r m => ?_ },
    fun m => φ'.apply_symm_apply (φ m)⟩
  obtain ⟨a, rfl⟩ := hs r
  refine φ'.injective ((φ'.apply_symm_apply _).trans ((h a m).trans (Eq.trans ?_ (h' a _).symm)))
  exact congrArg (b a • ·) (φ'.apply_symm_apply (φ m)).symm

open DescentPullback in
/-- Along an isomorphism of rings the map of base changes is injective. -/
theorem injective_baseMap {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] {f : R →+* S}
    {g : S →+* T} {c : R →+* T} (h : c = g.comp f) (hg : Function.Bijective g)
    (M : ModuleCat.{u} R) : Function.Injective (baseMap h M) := by
  let e := RingEquiv.ofBijective g hg
  have he : e.symm.toRingHom.comp g = RingHom.id S := RingHom.ext fun s => e.symm_apply_apply s
  have h' : f = e.symm.toRingHom.comp c := by
    rw [h, ← RingHom.comp_assoc, he, RingHom.id_comp]
  refine Function.LeftInverse.injective (g := baseMap h' M) fun a => ?_
  have h₁ := (RingHom.id_comp f).symm
  rw [baseMap_baseMap h h' (he ▸ h₁), baseMap_congr he _ h₁, baseMap_self]

section Legs

variable {k : Type u} [CommRing k] {B Y : SSet.{u + 1}} [Quasicategory Y]
  (π : B ⟶ nerve (CommAlgCat.{u} k)) (q : Y ⟶ B) {ι : Type (u + 1)} {u : ι → Y _⦋0⦌}

/-- An invertible edge gives an isomorphism of rings. -/
theorem bijective_pointMap {y z : Y _⦋0⦌} {e : SSet.Edge y z} (he : IsInvertibleEdge e) :
    Function.Bijective (pointMap π q e).hom := by
  have := (isInvertibleEdge_iff_isIso_class e).1 he
  rw [← pointRingFunctor_map_homMk]
  exact (CommAlgCat.algEquivOfIso
    ((pointRingFunctor π q).mapIso (asIso (homMk e.toTruncated)))).bijective

/-- Legs move along edges. -/
theorem exists_leg_edge {i : ι} {z z' : Y _⦋0⦌} (x : PointOver u i z) (h : SSet.Edge z z') :
    ∃ (x' : PointOver u i z') (l : SSet.Edge x.1 x'.1), (atlasMap u i).app _ l.edge = h.edge := by
  obtain ⟨e, h₁, h₂⟩ := (altSlice.leftFibrations_forget
    (SSet.const (u i) : Δ[0] ⟶ Y)).exists_lift_edge x.1 h.edge (h.src_eq.trans x.2.symm)
  refine ⟨⟨(altSlice (SSet.const (u i) : Δ[0] ⟶ Y)).δ 0 e, ?_⟩, SSet.Edge.mk e h₁ rfl, h₂⟩
  rw [δ_naturality_apply, h₂, h.tgt_eq]

variable {π q}

/-- Maps of the modules commute with the gluing at a point when they do so at an equivalent one. -/
theorem ModuleDescentDatum.comm_of_isInvertibleEdge [Fact (leftFibrations q)]
    {D D' : ModuleDescentDatum π q u} {i j : ι}
    (a : D.obj i ⟶ D'.obj i) (b : D.obj j ⟶ D'.obj j) {z z' : Y _⦋0⦌} {h : SSet.Edge z z'}
    (hh : IsInvertibleEdge h)
    (H : ∀ (x : PointOver u i z') (y : PointOver u j z') m,
      (D'.iso i j z' x y).hom ((ModuleCat.extendScalars (projectionMap π q u x)).map a m) =
        (ModuleCat.extendScalars (projectionMap π q u y)).map b ((D.iso i j z' x y).hom m))
    (x : PointOver u i z) (y : PointOver u j z) :
    (ModuleCat.extendScalars (projectionMap π q u x)).map a ≫ (D'.iso i j z x y).hom =
      (D.iso i j z x y).hom ≫ (ModuleCat.extendScalars (projectionMap π q u y)).map b := by
  refine ModuleCat.hom_ext ((ModuleCat.isSemilinearBaseChange_oneTmul _ _).hom_ext fun m => ?_)
  obtain ⟨x', s, hs⟩ := exists_leg_edge x h
  obtain ⟨y', t, ht⟩ := exists_leg_edge y h
  have c₁ := projectionMap_comp π q u t h ht
  refine injective_baseMap c₁ (bijective_pointMap _ _ hh) (D'.obj j) ?_
  refine (DescentPullback.iso_oneTmul_of_overEdges D' x y x' y' s t h hs ht (a m)).symm.trans
    ((H x' y' (ModuleCat.oneTmul _ _ m)).trans ?_)
  exact (congrArg _ (DescentPullback.iso_oneTmul_of_overEdges D x y x' y' s t h hs ht m)).trans
    (DescentPullback.baseMap_map c₁ b _).symm

end Legs

namespace Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k} {ι : Type (u + 1)}
  {u : ι → Y.points _⦋0⦌}

/-- Each member has a leg at a dg point that carries an isomorphism of rings and from which all
legs at dg points are reached by maps of dg points. -/
theorem exists_leg_model (i : ι) :
    ∃ (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (x₀ : PointOver u i ((dgPoints.point Y).app _ w)),
      Function.Bijective (projectionMap (animatedAlgebras.piZero k) Y.proj u x₀) ∧
      ∀ (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (x : PointOver u i ((dgPoints.point Y).app _ v)),
        ∃ (E : SSet.Edge w v) (e : SSet.Edge x₀.1 x.1),
          (e.map (atlasMap u i)).edge = (E.map (dgPoints.point Y)).edge := by
  have := pointSlice.quasicategory_base Y
  have hd := SatakeTheory.AnimatedEquivalence.isEquivalence_dgPoints_fst Y
  obtain ⟨w, a, ha⟩ := hd.exists_edge_to_app (u i)
  obtain ⟨b, -, ⟨s⟩, -⟩ := id ha
  obtain ⟨x₀, h₀, he₀⟩ := exists_slicePointEdge_eq a
  refine ⟨w, ⟨x₀, h₀⟩, ?_, fun v x => ?_⟩
  · have h := bijective_pointMap (animatedAlgebras.piZero k) Y.proj ha
    refine Eq.mpr (congrArg (fun e => Function.Bijective
      (pointMap (animatedAlgebras.piZero k) Y.proj e).hom) ?_) h
    exact SSet.Edge.ext he₀
  · obtain ⟨E, ⟨t⟩⟩ := hd.exists_edge_lift b ((slicePointEdge x.1).ofEq rfl x.2)
    obtain ⟨t'⟩ := (TwoCells.nonempty_compStruct_iff a (E.map (dgPoints.point Y))
        ((slicePointEdge x.1).ofEq rfl x.2)).2 (by
      refine (congrArg (homMk a.toTruncated ≫ ·)
        ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t⟩).symm).trans
          ((Category.assoc _ _ _).symm.trans ?_)
      refine (congrArg (· ≫ _) (((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s⟩).trans
        (Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj Y.points) _))).trans ?_
      exact Category.id_comp _)
    obtain ⟨e, he⟩ := exists_edge_of_compStruct_slicePointEdge (x := x₀) (x' := x.1)
      (d := (E.map (dgPoints.point Y)).ofEq h₀.symm x.2.symm) (t'.ofEq he₀.symm rfl rfl)
    exact ⟨E, e, he⟩

variable {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌}

/-- At a dg point a sheaf is represented by one module only. -/
theorem module_eq_of_underlyingEvaluation {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {M M' : SemifreeModule (algebraOf ((dgPoints.algebra Y).app _ v)).1.obj}
    (hM : ((underlyingEvaluation Y v).app _ F).1.1 =
      (moduleObject (algebraOf ((dgPoints.algebra Y).app _ v)) M).1.1)
    (hM' : ((underlyingEvaluation Y v).app _ F).1.1 =
      (moduleObject (algebraOf ((dgPoints.algebra Y).app _ v)) M').1.1) : M = M' := by
  have h := (sheafPair_eq F hM).trans (sheafPair_eq F hM').symm
  rw [SemifreePair.mk.injEq] at h
  exact eq_of_heq h.2

/-- Every element of the ring of a point is the component of a cycle of degree zero. -/
theorem surjective_cycleComponent (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    Function.Surjective (dgPoints.cycleComponent v) := fun r => by
  obtain ⟨b, rfl⟩ := (dgPoints.pointRingEquiv v).surjective r
  obtain ⟨a, rfl⟩ : ∃ a, CommDGAlgCat.toZeroHomology _ a = b := Ideal.Quotient.mk_surjective b
  exact ⟨a, (dgPoints.pointRingEquiv_toZeroHomology v a).symm⟩

variable {D D' : ModuleDescentDatum (animatedAlgebras.piZero k) Y.proj u}

/-- Two degree-zero pullbacks of a sheaf agree at the dg points. -/
theorem exists_legEquiv (h : IsDegreeZeroPullback Y u F D) (h' : IsDegreeZeroPullback Y u F D') :
    ∃ ψ : ∀ (i : ι) (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
        (x : PointOver u i ((dgPoints.point Y).app _ v)),
        ((ModuleCat.extendScalars
            (projectionMap (animatedAlgebras.piZero k) Y.proj u x)).obj (D.obj i) :
              ModuleCat.{u} _) ≃ₗ[pointRing (animatedAlgebras.piZero k) Y.proj
          ((dgPoints.point Y).app _ v)]
        ((ModuleCat.extendScalars
            (projectionMap (animatedAlgebras.piZero k) Y.proj u x)).obj (D'.obj i) :
              ModuleCat.{u} _),
      (∀ i j v x y m, ψ j v y ((D.iso i j _ x y).hom m) = (D'.iso i j _ x y).hom (ψ i v x m)) ∧
      ∀ (i : ι) (v v' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (E : SSet.Edge v v')
        (x : PointOver u i ((dgPoints.point Y).app _ v))
        (x' : PointOver u i ((dgPoints.point Y).app _ v')) (e : SSet.Edge x.1 x'.1),
        (e.map (atlasMap u i)).edge = (E.map (dgPoints.point Y)).edge → ∀ m m',
          ψ i v x (ModuleCat.oneTmul _ (D.obj i) m) = ModuleCat.oneTmul _ (D'.obj i) m' →
          ψ i v' x' (ModuleCat.oneTmul _ (D.obj i) m) = ModuleCat.oneTmul _ (D'.obj i) m' := by
  obtain ⟨M, f, φ, hM, hf, hl, hi, hn⟩ := h
  obtain ⟨M', f', φ', hM', hf', hl', hi', hn'⟩ := h'
  obtain rfl : M = M' := funext fun v => module_eq_of_underlyingEvaluation (hM v) (hM' v)
  obtain rfl : f = f' := funext fun v => funext fun v' => funext fun E => Arrow.mk_injective _ _
    (SemifreePair.arrowMk_eq_of_edge_eq _ _ ((hf v v' E).trans (hf' v v' E).symm))
  choose e he using fun i v x => exists_linearEquiv_of_semilinear
    (surjective_cycleComponent v) (hl i v x) (hl' i v x)
  refine ⟨e, fun i j v x y m => ?_, fun i v v' E x x' s hs m m' hm => ?_⟩
  · refine (φ' j v y).injective ((he j v y _).trans ((congrArg (φ j v y) (hi i j v x y m)).trans
      (((φ j v y).apply_symm_apply _).trans ((he i v x m).symm.trans ?_))))
    exact (((φ' j v y).apply_symm_apply _).symm.trans
      (congrArg (φ' j v y) (hi' i j v x y _).symm))
  · refine (φ' i v' x').injective ((he i v' x' _).trans ((hn i v v' E x x' s hs m).trans
      (Eq.trans ?_ (hn' i v v' E x x' s hs m').symm)))
    exact congrArg _ ((he i v x _).symm.trans (congrArg (φ' i v x) hm))

/-- **A sheaf has one degree-zero pullback**, up to isomorphism. -/
theorem nonempty_iso_of_isDegreeZeroPullback (h : IsDegreeZeroPullback Y u F D)
    (h' : IsDegreeZeroPullback Y u F D') : Nonempty (D ≅ D') := by
  have := pointSlice.quasicategory_base Y
  obtain ⟨ψ, hψ, hn⟩ := exists_legEquiv h h'
  choose w x₀ hb hx₀ using exists_leg_model (u := u)
  have hb' : ∀ i (V : ModuleCat.{u} (pointRing (animatedAlgebras.piZero k) Y.proj (u i))),
      Function.Bijective (ModuleCat.oneTmul
        (projectionMap (animatedAlgebras.piZero k) Y.proj u (x₀ i)) V) :=
    fun i V => (ModuleCat.isSemilinearBaseChange_oneTmul _ V).bijective (hb i)
  choose α hα using fun i => exists_linearEquiv_of_bijective (hb' i (D.obj i)) (hb' i (D'.obj i))
    (ψ i (w i) (x₀ i))
  have hα' : ∀ i v x m, ψ i v x (ModuleCat.oneTmul _ (D.obj i) m) =
      ModuleCat.oneTmul _ (D'.obj i) (α i m) := fun i v x m => by
    obtain ⟨E, e, he⟩ := hx₀ i v x
    exact hn i _ v E _ x e he m _ (hα i m).symm
  refine ⟨ModuleDescentDatum.isoMk (fun i => (α i).toModuleIso) fun i j p => ?_⟩
  obtain ⟨v, h, hh⟩ :=
    (SatakeTheory.AnimatedEquivalence.isEquivalence_dgPoints_fst Y).exists_edge_to_app p.1.1
  have hy : ∀ i v x n, ψ i v x n = (ModuleCat.extendScalars _).map (α i).toModuleIso.hom n :=
    fun i v x => LinearMap.congr_fun ((ModuleCat.isSemilinearBaseChange_oneTmul _ (D.obj i)).hom_ext
      (g := (ψ i v x).toLinearMap) (g' := ((ModuleCat.extendScalars _).map
        (α i).toModuleIso.hom).hom) fun m => hα' i v x m)
  refine ModuleDescentDatum.comm_of_isInvertibleEdge _ _ hh (fun x y m => ?_) (overlap.fst p)
    (overlap.snd p)
  exact (congrArg (D'.iso i j _ x y).hom (hy i v x m).symm).trans
    ((hψ i j v x y m).symm.trans (hy j v y _))

end Prestack

end DerivedGeometry

end
