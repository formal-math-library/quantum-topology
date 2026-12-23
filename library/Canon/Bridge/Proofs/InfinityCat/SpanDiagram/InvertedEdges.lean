import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.OperadLift
import Canon.Lemmas.InfinityCat.CatTransfer.HomotopySquare
import Canon.Lemmas.InfinityCat.CommutativeModules.InertLift
import Canon.Lemmas.InfinityCat.CommutativeModules.Over
import Canon.Lemmas.InfinityCat.CommutativeModules.ProjInner
import Canon.Lemmas.InfinityCat.NerveEquivalent
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.SSet.CommaNerve

/-!
# Correspondences with equivalences for legs are inverted

A correspondence of tuples over an invertible map of positions whose maps of entries act by
equivalences acts by an equivalence.  So a lift to the operad of presentable infinity-categories
sends it to an invertible edge, and so does the map to modules over the units, its pushes along
semi-inert maps being correspondences of the same kind.

See more: Lurie, *Higher algebra*, Section 3.3.3.

## Main results

* `InfinityCat.IsEquivalence.exists_terminal_inverse`: an inverse as a right adjoint.
* `InfinityCat.PrLTensor.isInvertibleEdge_of_isEquivalence_functor`: conservativity over
  invertible maps of positions.
* `InfinityCat.commutativeModulesOver.isInvertibleEdge_of_values`: detection by the values.
* `InfinityCat.spanDiagramsOver.isInvertibleEdge_lift`: the lift inverts such edges.
* `InfinityCat.spanDiagramsOver.isInvertibleEdge_toModules`: so does the map to modules.
-/

universe v t w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet
open CobordismGeneral.FirstVertex CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

/-- An equivalence with terminal arrows has an inverse with a counit of terminal arrows. -/
theorem IsEquivalence.exists_terminal_inverse {C D : SSet.{u}} {f : C ⟶ D}
    (hf : IsEquivalence f) (hex : HasTerminalArrows f) :
    ∃ (G : D ⟶ C) (ε : D ⊗ Δ[1] ⟶ D), IsEquivalence G ∧ ι₀ ≫ ε = G ≫ f ∧ ι₁ ≫ ε = 𝟙 D ∧
      ∀ d, IsTerminalArrow f (G.app _ d) (homotopyTrace ε d) := by
  obtain ⟨hC, hD, G, h₁, h₂⟩ := id hf
  have hG : IsEquivalence G := ⟨hD, hC, f, h₂.symm, h₁.symm⟩
  obtain ⟨ε, ε₀, ε₁, hε⟩ := h₂
  refine ⟨G, ε, hG, ε₀, ε₁, fun d => ?_⟩
  let α : Edge (f.app _ (G.app _ d)) d := MapEdge.component ε ε₀ ε₁ d
  have hα : IsHomUniversal f α := fun x => by
    have : IsIso (SSet.Truncated.HomotopyCategory.homMk α.toTruncated) :=
      (SSet.isInvertibleEdge_iff_isIso_homMk α).1 ((isInvertibleEdge_iff_edge α).1
        (show IsInvertibleEdge α from
          isInvertibleEdge_of_edge_eq (f := Edge.mk' (homotopyTrace ε d)) rfl (hε d)))
    exact (asIso (SSet.Truncated.HomotopyCategory.homMk α.toTruncated)).homToEquiv.bijective.comp
      (hf.bijective_map x _)
  exact hα.isTerminalArrow_of_hasTerminalArrows hex

/-- Naturally equivalent diagrams of infinity-categories have equivalences at the same edges. -/
theorem isEquivalence_functor_of_areNaturallyEquivalent {K : SSet.{u + 1}}
    {Ψ Ψ' : K ⟶ CatInfty.{u}} (h : AreNaturallyEquivalent Ψ Ψ') {k l : K _⦋0⦌} (a : Edge k l)
    (ha : IsEquivalence (CatInfty.functor (a.map Ψ')).hom) :
    IsEquivalence (CatInfty.functor (a.map Ψ)).hom := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  obtain ⟨d, ⟨s⟩, ⟨t⟩⟩ := exists_compStruct_of_homotopy H h₀ h₁ a
  have hc : ∀ x : K _⦋0⦌, IsEquivalence (CatInfty.functor (MapEdge.component H h₀ h₁ x)).hom :=
    fun x => CatTransfer.isEquivalence_functor (isInvertibleEdge_of_edge_eq
      (f := Edge.mk' (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H))) rfl (hH x))
  refine (hc l).of_comp_right (((hc k).comp ha).of_areNaturallyEquivalent ?_)
  have : Quasicategory (CatInfty.obj (Ψ'.app _ l)).obj := (CatInfty.obj _).property
  exact (CatTransfer.areNaturallyEquivalent_functor_compStruct t).symm.trans
    (CatTransfer.areNaturallyEquivalent_functor_compStruct s)

/-- A product of equivalences along a bijection of the indices is an equivalence. -/
theorem isEquivalence_piSSetLift_reindex {n m : ℕ} {A : Fin n → SSet.{u}} {B : Fin m → SSet.{u}}
    [∀ q, Quasicategory (A q)] [∀ j, Quasicategory (B j)] (e : Fin m ≃ Fin n)
    (g : ∀ j, A (e j) ⟶ B j) (hg : ∀ j, IsEquivalence (g j)) :
    IsEquivalence (piSSetLift fun j => piSSetProj (X := A) (e j) ≫ g j) := by
  choose G hG₁ hG₂ using fun j => (hg j).2.2
  refine ⟨inferInstance, inferInstance, piSSetLift fun q => piSSetProj (X := B) (e.symm q) ≫
    G (e.symm q) ≫ eqToHom (congrArg A (e.apply_symm_apply q)), ?_, ?_⟩
  · have k : ∀ {q q' : Fin n} (h : q' = q),
        piSSetProj (X := A) q' ≫ eqToHom (congrArg A h) = piSSetProj q := by
      rintro q _ rfl
      exact Category.comp_id _
    rw [show 𝟙 (piSSet A) = piSSetLift fun q => piSSetProj (X := A) (e (e.symm q)) ≫
        eqToHom (congrArg A (e.apply_symm_apply q)) from
      piSSet_hom_ext fun q => by
        rw [piSSetLift_proj, Category.id_comp, k (e.apply_symm_apply q)],
      show (piSSetLift fun j => piSSetProj (X := A) (e j) ≫ g j) ≫
          (piSSetLift fun q => piSSetProj (X := B) (e.symm q) ≫
            G (e.symm q) ≫ eqToHom (congrArg A (e.apply_symm_apply q))) =
        piSSetLift fun q => piSSetProj (X := A) (e (e.symm q)) ≫
          (g (e.symm q) ≫ G (e.symm q)) ≫ eqToHom (congrArg A (e.apply_symm_apply q)) from
      piSSet_hom_ext fun q => by
        rw [Category.assoc, piSSetLift_proj, ← Category.assoc, piSSetLift_proj, piSSetLift_proj]
        simp only [Category.assoc]]
    exact AreNaturallyEquivalent.piSSet_lift fun q => by
      simpa only [Category.id_comp] using
        ((hG₁ (e.symm q)).comp_right (eqToHom (congrArg A (e.apply_symm_apply q)))).comp_left
          (piSSetProj (X := A) (e (e.symm q)))
  · have k : ∀ (j' j : Fin m) (hj : j' = j) (he : e j' = e j),
        piSSetProj (X := B) j' ≫ G j' ≫ eqToHom (congrArg A he) = piSSetProj j ≫ G j := by
      rintro j' _ rfl he
      exact congrArg (_ ≫ ·) (Category.comp_id _)
    rw [show 𝟙 (piSSet B) = piSSetLift fun j => piSSetProj (X := B) j ≫ 𝟙 _ from
      piSSet_hom_ext fun j => by rw [piSSetLift_proj, Category.id_comp, Category.comp_id],
      show (piSSetLift fun q => piSSetProj (X := B) (e.symm q) ≫
            G (e.symm q) ≫ eqToHom (congrArg A (e.apply_symm_apply q))) ≫
          (piSSetLift fun j => piSSetProj (X := A) (e j) ≫ g j) =
        piSSetLift fun j => piSSetProj (X := B) j ≫ G j ≫ g j from
      piSSet_hom_ext fun j => by
        rw [Category.assoc, piSSetLift_proj, ← Category.assoc, piSSetLift_proj, piSSetLift_proj,
          k _ j (e.symm_apply_apply j) (congrArg e (e.symm_apply_apply j)), Category.assoc]]
    exact AreNaturallyEquivalent.piSSet_lift fun j => (hG₂ j).comp_left _

/-- The factors of an equivalence of products with objects are equivalences. -/
theorem isEquivalence_factor {n m : ℕ} {A : Fin n → SSet.{u}} {B : Fin m → SSet.{u}}
    [∀ q, Quasicategory (A q)] [∀ j, Quasicategory (B j)] (i : Fin m → Fin n)
    (hi : Function.Injective i) (g : ∀ j, A (i j) ⟶ B j) (x : ∀ q, (A q) _⦋0⦌)
    (h : IsEquivalence (piSSetLift fun j => piSSetProj (X := A) (i j) ≫ g j)) (j : Fin m) :
    IsEquivalence (g j) := by
  obtain ⟨-, -, G, h₁, h₂⟩ := h
  let sX := piSSetInsert (X := A) (i j) fun q _ => x q
  let sY := piSSetInsert (X := B) j fun p _ => (g p).app _ (x (i p))
  have hX : sX ≫ (piSSetLift fun j => piSSetProj (X := A) (i j) ≫ g j) = g j ≫ sY :=
    piSSet_hom_ext fun p => by
      rw [Category.assoc, piSSetLift_proj, Category.assoc, ← Category.assoc]
      rcases eq_or_ne p j with rfl | hp
      · rw [piSSetInsert_proj_self, piSSetInsert_proj_self, Category.id_comp, Category.comp_id]
      · rw [piSSetInsert_proj_of_ne _ _ (fun e => hp (hi e)), piSSetInsert_proj_of_ne _ _ hp,
          SSet.const_comp, SSet.comp_const]
  refine ⟨inferInstance, inferInstance, sY ≫ G ≫ piSSetProj (i j), ?_, ?_⟩
  · have e := (h₁.comp_left sX).comp_right (piSSetProj (X := A) (i j))
    simp only [Category.assoc, Category.id_comp, reassoc_of% hX] at e
    rwa [piSSetInsert_proj_self] at e
  · have e := (h₂.comp_left sY).comp_right (piSSetProj (X := B) j)
    simp only [Category.assoc, Category.id_comp, piSSetLift_proj] at e
    rw [piSSetInsert_proj_self] at e
    simpa only [Category.assoc] using e

/-- An invertible map of pointed sets has one preimage at every point. -/
theorem FinPtd.isInert_of_isIso {a b : FinPtd.{u}} (f : a ⟶ b) [IsIso f] : FinPtd.IsInert f := by
  intro j
  have h : ((inv f) j).bind f = some j := congrFun (IsIso.inv_hom_id f) j
  obtain ⟨i, hi, hf⟩ := Option.bind_eq_some_iff.1 h
  refine ⟨i, hf, fun i' hi' => Option.some.inj ?_⟩
  have h' : (f i').bind (inv f) = some i' := congrFun (IsIso.hom_inv_id f) i'
  rw [hi', Option.bind_some] at h'
  exact h'.symm.trans hi

/-- An invertible map of pointed sets keeps every point. -/
theorem FinPtd.exists_image_of_isIso {a b : FinPtd.{u}} (f : a ⟶ b) [IsIso f] (i : Fin a.card) :
    ∃ j, f i = some j := by
  have h : (f i).bind (inv f) = some i := congrFun (IsIso.hom_inv_id f) i
  obtain ⟨j, hj, -⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨j, hj⟩

/-- An invertible edge of pointed sets is an invertible map. -/
theorem NFin.isIso_hom_of_isInvertibleEdge {e : NFin.{u} _⦋1⦌}
    (he : NFin.{u}.IsInvertibleEdge e) : IsIso (ComposableArrows.hom e) := by
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact isIso_of_isInvertibleEdge_edgeMk f
    ((isInvertibleEdge_iff_edge (nerve.edgeMk f)).2 he)

namespace PrLTensor

open PresentableFamily

/-- **An edge of the operad over an invertible map whose functor of products is an equivalence is
invertible.** -/
theorem isInvertibleEdge_of_isEquivalence_functor {x y : PrLTensor.{w, u} _⦋0⦌} (e : Edge x y)
    (hp : NFin.{u + 1}.IsInvertibleEdge (proj.app _ e.edge))
    (he : IsEquivalence (CatInfty.functor (e.map toCatInfty)).hom) :
    PrLTensor.{w, u}.IsInvertibleEdge e.edge := by
  obtain ⟨s, rfl, rfl⟩ := e
  obtain ⟨⟨n, A⟩, ⟨m, B⟩, h, rfl⟩ := exists_eq_homEdge s
  let α : Fin n → Option (Fin m) := CatFamily.index h.1
  have hinert : ∀ j, ∃! i, α i = some j := by
    have hα := NFin.isIso_hom_of_isInvertibleEdge
      ((congrArg NFin.{u + 1}.IsInvertibleEdge (proj_app_edge_ofNerve h)).mp hp)
    exact @FinPtd.isInert_of_isIso (FinPtd.of.{u + 1} n) (FinPtd.of m) α hα
  choose i hi hu using hinert
  have hinj : Function.Injective i := fun a b hab =>
    Option.some.inj ((hi a).symm.trans ((congrArg α hab).trans (hi b)))
  let ι : ∀ j, (A (i j)).carrier ⟶
      piSSet (fun q : {q // α q = some j} => (A q.1).carrier) := fun j =>
    piSSetLift fun q => eqToHom (congrArg (fun r => (A r).carrier) (hu j q.1 q.2).symm)
  have hι : ∀ j, piSSetProj (X := fun q => (A q).carrier) (i j) ≫ ι j =
      piSSetLift fun q : {q // α q = some j} => piSSetProj (X := fun q => (A q).carrier) q.1 :=
    fun j => piSSet_hom_ext fun q => by
      rw [Category.assoc, piSSetLift_proj, piSSetLift_proj]
      have k : ∀ (r r' : Fin n) (hr : r = r'),
          piSSetProj (X := fun q => (A q).carrier) r ≫
            eqToHom (congrArg (fun r => (A r).carrier) hr) = piSSetProj r' := by
        rintro r _ rfl
        exact Category.comp_id _
      exact k _ _ (hu j q.1 q.2).symm
  let g : ∀ j, (A (i j)).carrier ⟶ (B j).carrier := fun j => ι j ≫ CatFamily.operation h.1 j
  have hprod : CatFamily.productHom (show toCatFamily ⟨n, A⟩ ⟶ toCatFamily ⟨m, B⟩ from h.1) =
      piSSetLift fun j => piSSetProj (X := fun q => (A q).carrier) (i j) ≫ g j :=
    piSSet_hom_ext fun j => by
      refine (piSSetLift_proj _ j).trans (Eq.trans ?_ (piSSetLift_proj _ j).symm)
      exact (congrArg (· ≫ CatFamily.operation h.1 j) (hι j).symm).trans (Category.assoc _ _ _)
  have hQ : IsEquivalence (piSSetLift fun j =>
      piSSetProj (X := fun q => (A q).carrier) (i j) ≫ g j) := by
    rw [← hprod, ← mapOf_toCatInfty_homEdge h]
    exact he
  have hg : ∀ j, IsEquivalence (g j) := by
    have hne : ∀ q, Nonempty ((A q).carrier _⦋0⦌) := fun q => by
      have hE : IsEmpty (((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) _⦋0⦌) :=
        ⟨fun z => z.2.elim⟩
      obtain ⟨c, -⟩ := (A q).isPresentable.1 _ (fun _ => inferInstance)
        (SSet.fromOfIsEmptyVertices hE (A q).carrier)
      exact ⟨SSet.coconeApex c⟩
    exact isEquivalence_factor (A := fun q => (A q).carrier) (B := fun j => (B j).carrier)
      i hinj g (fun q => (hne q).some) hQ
  have hu' : IsUniversalHom h := fun j => by
    have hσ : Function.Bijective fun _ : Unit => (⟨i j, hi j⟩ : {q // α q = some j}) :=
      ⟨fun _ _ _ => rfl, fun q => ⟨(), Subtype.ext (hu j q.1 q.2).symm⟩⟩
    refine cast (congrArg (fun r => IsUniversalMultilinear.{w} r) ?_)
      ((isUniversalMultilinear_reindex.{w}
        (X := fun q : {q // α q = some j} => (A q.1).carrier) hσ).comp
          (isUniversalMultilinear_of_isEquivalence.{w} (hg j)))
    have hP : piSSetProj (X := fun q : {q // α q = some j} => (A q.1).carrier) ⟨i j, hi j⟩ ≫
        ι j = 𝟙 _ := piSSet_hom_ext fun q => by
      obtain ⟨q, hq⟩ := q
      obtain rfl := hu j q hq
      rw [Category.assoc, piSSetLift_proj]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    refine piSSet_hom_ext fun _ => ?_
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ g j) (piSSetLift_proj _ _))).trans
        (((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ CatFamily.operation h.1 j) hP)).trans (Category.id_comp _))
  exact IsCoCartesianEdge.isInvertibleEdge_of_base innerFibration_proj.{w, u}
    (Edge.mk' (homEdge h)) (isCoCartesianEdge_of_isUniversalHom h hu') hp

end PrLTensor

namespace commutativeModulesOver

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}
  {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

/-- **A map of modules over an invertible map of pointed sets is invertible if its values at the
semi-inert maps with constant target are coCartesian.** -/
theorem isInvertibleEdge_of_values [InnerFibration q]
    (e : (commutativeModulesOver q A : SSet.{u}) _⦋1⦌)
    (hp : NFin.{u}.IsInvertibleEdge ((commutativeModulesOver.proj q A).app _ e))
    (hv : ∀ (s : semiInertArrows.{u} _⦋1⦌)
      (h : (commutativeModules.toFinPointed q).app _ e.1 = semiInertArrows.source.app _ s),
      (∃ T, semiInertArrows.target.app _ s = NFin.{u}.σ 0 T) →
        IsCoCartesianEdge q (commutativeModules.value e.1 s h)) :
    (commutativeModulesOver q A : SSet.{u}).IsInvertibleEdge e := by
  have hfib : InnerFibration (commutativeModulesOver.proj q A) :=
    Straightening.innerFibration_of_isPullback (isPullback_proj q A)
      (commutativeModules.innerFibration_proj q)
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hin : NFin.IsInertEdge ((commutativeModules.toFinPointed q).app _ e.1) :=
    @FinPtd.isInert_of_isIso _ _ _ (NFin.isIso_hom_of_isInvertibleEdge hp)
  exact IsCoCartesianEdge.isInvertibleEdge_of_base hfib (Edge.mk' e)
    (IsCoCartesianEdge.of_isPullback (isPullback_proj q A)
      (commutativeModules.isCoCartesianEdge_proj_of_inert e.1 hin hv)) hp

end commutativeModulesOver

namespace PointedTuple

variable {C : Type t} [Category.{v} C] {F : PointedTuple C ⥤ SSet.{u}}
  {V : C → PresentableObj.{w, u}} {ev : ∀ Y : C, F.obj ((constant 1).obj (op Y)) ⟶ (V Y).carrier}

/-- **A map of tuples that is invertible on positions and acts by equivalences on entries acts by
an equivalence.** -/
theorem isEquivalence_map_of_entries (hev : ∀ Y, IsEquivalence (ev Y))
    (hψ : ∀ X : PointedTuple C,
      IsEquivalence (piSSetLift fun i => F.map (X.inert i) ≫ ev (X.obj i)))
    {X Y : PointedTuple C} (f : X ⟶ Y) [IsIso (toFinPtd.map f)]
    (hm : ∀ i j (h : f.index i = some j),
      IsEquivalence (F.map ((constant (C := C) 1).map (f.map i j h).op))) :
    IsEquivalence (F.map f) := by
  have hf' : ∀ j : Fin Y.index.card, ∃! i : Fin X.index.card, f.index i = some j :=
    FinPtd.isInert_of_isIso (toFinPtd.map f)
  choose i hi hu using hf'
  have hbij : Function.Bijective i := by
    refine ⟨fun a b hab => Option.some.inj ((hi a).symm.trans ((congrArg f.index hab).trans
      (hi b))), fun q => ?_⟩
    obtain ⟨j, hj⟩ := FinPtd.exists_image_of_isIso (toFinPtd.map f) q
    exact ⟨j, (hu j q hj).symm⟩
  have hinv : ∀ j, ∃ G, AreNaturallyEquivalent (ev (X.obj (i j)) ≫ G) (𝟙 _) ∧ IsEquivalence G :=
    fun j => by
      obtain ⟨h₁, h₂, G, hG₁, hG₂⟩ := id (hev (X.obj (i j)))
      exact ⟨G, hG₁.symm, h₂, h₁, ev _, hG₂.symm, hG₁.symm⟩
  choose G hG hGe using hinv
  let b := fun j => (constant (C := C) 1).map (f.map (i j) j (hi j)).op
  let g := fun j => G j ≫ F.map (b j) ≫ ev (Y.obj j)
  have hQ := isEquivalence_piSSetLift_reindex (A := fun q => (V (X.obj q)).carrier)
    (B := fun j => (V (Y.obj j)).carrier) (Equiv.ofBijective i hbij) g
    fun j => (hGe j).comp ((hm (i j) j (hi j)).comp (hev _))
  refine (hψ Y).of_comp_right (((hψ X).comp hQ).of_areNaturallyEquivalent ?_)
  have hl : (F.map f ≫ piSSetLift fun j => F.map (Y.inert j) ≫ ev (Y.obj j)) =
      piSSetLift fun j => F.map (X.inert (i j)) ≫ F.map (b j) ≫ ev (Y.obj j) :=
    piSSet_hom_ext fun j => by
      have h := (F.map_comp f (Y.inert j)).symm.trans
        ((congrArg F.map (inert_natural f (hi j) (hu j)).symm).trans
          (F.map_comp (X.inert (i j)) (b j)))
      rw [Category.assoc, piSSetLift_proj, piSSetLift_proj, reassoc_of% h]
  have hr : ((piSSetLift fun i => F.map (X.inert i) ≫ ev (X.obj i)) ≫
      piSSetLift fun j => piSSetProj (X := fun q => (V (X.obj q)).carrier) (i j) ≫ g j) =
      piSSetLift fun j =>
        F.map (X.inert (i j)) ≫ (ev (X.obj (i j)) ≫ G j) ≫ F.map (b j) ≫ ev (Y.obj j) :=
    piSSet_hom_ext fun j => by
      rw [Category.assoc, piSSetLift_proj, piSSetLift_proj, ← Category.assoc, piSSetLift_proj]
      simp only [g, Category.assoc]
  refine hl ▸ hr ▸ AreNaturallyEquivalent.piSSet_lift fun j => ?_
  have := (hev (X.obj (i j))).1
  have h := ((hG j).comp_right (F.map (b j) ≫ ev (Y.obj j))).comp_left (F.map (X.inert (i j)))
  rwa [Category.id_comp] at h

end PointedTuple

namespace spanDiagramsOver

open PointedTuple SpanShape SpanDescent

variable {C : Type (u + 1)} [Category.{u} C] {F : PointedTuple C ⥤ SSet.{u}}
  (hF : ∀ X, Quasicategory (F.obj X)) {V : C → PresentableObj.{w, u}}
  {ev : ∀ Y : C, F.obj ((constant 1).obj (op Y)) ⟶ (V Y).carrier}
  (hev : ∀ Y, IsEquivalence (ev Y))
  (hψ : ∀ X : PointedTuple C,
    IsEquivalence (piSSetLift fun i => F.map (X.inert i) ≫ ev (X.obj i)))
  {Φ₀ : spanDiagramsOver F toFinPtd ⟶ CatInfty.{u}}
  (hΦ₀ : NatEquiv (firstVertex _ ≫ Φ₀)
    (diagram (sectionsFunctor F toFinPtd)
      fun _ => spanDiagrams.quasicategory_sectionsFunctor hF _))

omit hev hψ hΦ₀ in
/-- Over an invertible map of positions all legs are invertible on positions. -/
theorem isIso_toFinPtd_map_leg (e : (spanDiagramsOver F toFinPtd) _⦋1⦌)
    (hp : NFin.{u + 1}.IsInvertibleEdge ((proj F toFinPtd :
      spanDiagramsOver F toFinPtd ⟶ NFin.{u + 1}).app _ e))
    {a b : SpanShape.{u} 1} (h : a ≤ b) : IsIso (toFinPtd.map (e.1.1.1.map (homOfLE h))) := by
  let P : ComposableArrows FinPtd.{u + 1} 1 := e.1.2
  have hA : ∀ {i j : Fin 2} (φ : i ⟶ j), IsIso (P.map φ) := by
    intro i j φ
    fin_cases i <;> fin_cases j
    · rw [show φ = 𝟙 _ from Subsingleton.elim _ _, P.map_id]
      infer_instance
    · exact NFin.isIso_hom_of_isInvertibleEdge hp
    · exact absurd (leOfHom φ) (by decide)
    · rw [show φ = 𝟙 _ from Subsingleton.elim _ _, P.map_id]
      infer_instance
  have : IsIso ((SpanShape.lastFunctor 1 ⋙ P).map (homOfLE h)) :=
    hA ((SpanShape.lastFunctor 1).map (homOfLE h))
  change IsIso ((e.1.1.1 ⋙ toFinPtd).map _)
  rw [Functor.congr_hom e.2]
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' this inferInstance)

include hev hψ hΦ₀

/-- **A correspondence over an invertible map of positions with equivalences on entries acts by an
equivalence.** -/
theorem isEquivalence_functor_of_entries {x y : (spanDiagramsOver F toFinPtd) _⦋0⦌}
    (e : Edge x y)
    (hp : NFin.{u + 1}.IsInvertibleEdge ((proj F toFinPtd :
      spanDiagramsOver F toFinPtd ⟶ NFin.{u + 1}).app _ e.edge))
    (hent : ∀ {a b : SpanShape.{u} 1} (h : a ≤ b) i j
      (hij : (e.edge.1.1.1.map (homOfLE h)).index i = some j),
      IsEquivalence (F.map
        ((constant (C := C) 1).map ((e.edge.1.1.1.map (homOfLE h)).map i j hij).op))) :
    IsEquivalence (CatInfty.functor (e.map Φ₀)).hom := by
  obtain ⟨c, hc, he⟩ := exists_spanFunctor_pushPull hF hΦ₀
  have hleg : ∀ {a b : SpanShape.{u} 1} (h : a ≤ b),
      IsEquivalence (F.map (e.edge.1.1.1.map (homOfLE h))) := fun {a b} h => by
    have := isIso_toFinPtd_map_leg e.edge hp h
    exact isEquivalence_map_of_entries hev hψ _ (hent h)
  obtain ⟨G, ε, hG, h₀, h₁, hε⟩ := (hleg point_one_le_span).exists_terminal_inverse
    (e.edge.1.1.2.terminal point_one_le_span rfl)
  have := hF (e.edge.1.1.1.obj span)
  have := hF (x.1.1.1.obj firstPoint)
  have := hF (y.1.1.1.obj firstPoint)
  refine (hc y).of_comp_right (((hc x).comp ?_).of_areNaturallyEquivalent (he e h₀ h₁ hε).symm)
  rw [F.map_comp]
  exact ((isEquivalence_of_isIso _).comp (hleg firstPoint_le_span)).comp
    (hG.comp (isEquivalence_of_isIso _))

variable {Φ : spanDiagramsOver F toFinPtd ⟶ PrLTensor.{w, u}}
  (hΦ : Φ ≫ PrLTensor.proj = (proj F toFinPtd : spanDiagramsOver F toFinPtd ⟶ NFin.{u + 1}))
  (hΦF : AreNaturallyEquivalent (Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) Φ₀)

include hΦ hΦF

/-- **The lift to the operad inverts correspondences over invertible maps of positions with
equivalences on entries.** -/
theorem isInvertibleEdge_lift (e : (spanDiagramsOver F toFinPtd) _⦋1⦌)
    (hp : NFin.{u + 1}.IsInvertibleEdge ((proj F toFinPtd :
      spanDiagramsOver F toFinPtd ⟶ NFin.{u + 1}).app _ e))
    (hent : ∀ {a b : SpanShape.{u} 1} (h : a ≤ b) i j
      (hij : (e.1.1.1.map (homOfLE h)).index i = some j),
      IsEquivalence (F.map
        ((constant (C := C) 1).map ((e.1.1.1.map (homOfLE h)).map i j hij).op))) :
    PrLTensor.{w, u}.IsInvertibleEdge (Φ.app _ e) :=
  PrLTensor.isInvertibleEdge_of_isEquivalence_functor ((Edge.mk' e).map Φ)
    ((congrArg (fun φ : spanDiagramsOver F toFinPtd ⟶ NFin.{u + 1} =>
      NFin.{u + 1}.IsInvertibleEdge (φ.app _ e)) hΦ).mpr hp)
    (isEquivalence_functor_of_areNaturallyEquivalent hΦF (Edge.mk' e)
      (isEquivalence_functor_of_entries hF hev hψ hΦ₀ (Edge.mk' e) hp hent))

variable {one : C} (hone : Limits.IsTerminal one)
  (hunits : ∀ (n : ℕ) (a : ComposableArrows FinPtd.{u + 1} n),
    SpanShape.IsAdmissible F (SpanShape.lastFunctor.{u} n ⋙ a ⋙ PointedTuple.units hone))
  (hadm : ∀ n (z : (Pairs F).obj n), SpanShape.IsAdmissible F (pushDiagram hone z))
  (hinert : ∀ (x : (spanDiagramsOver F toFinPtd) _⦋0⦌) (p : (Pairs F) _⦋1⦌),
    p.1.1 = (spanDiagramsOver F toFinPtd).σ 0 x →
      NFin.IsInertEdge (semiInertArrows.target.app _ p.1.2) →
        IsCoCartesianEdge PrLTensor.proj.{w, u} (Φ.app _ ((push hone hadm).app _ p)))
  (hsec : IsOperadMap (𝟙 NFin.{u + 1}) PrLTensor.proj.{w, u} (units hone hunits ≫ Φ))

/-- **The map to modules over the units inverts correspondences over invertible maps of positions
with equivalences on entries.** -/
theorem isInvertibleEdge_toModules (e : (spanDiagramsOver F toFinPtd) _⦋1⦌)
    (hp : NFin.{u + 1}.IsInvertibleEdge ((proj F toFinPtd :
      spanDiagramsOver F toFinPtd ⟶ NFin.{u + 1}).app _ e))
    (hent : ∀ {a b : SpanShape.{u} 1} (h : a ≤ b) i j
      (hij : (e.1.1.1.map (homOfLE h)).index i = some j),
      IsEquivalence (F.map
        ((constant (C := C) 1).map ((e.1.1.1.map (homOfLE h)).map i j hij).op))) :
    (commutativeModulesOver PrLTensor.proj.{w, u} (algebraOfOperadMap hsec) :
      SSet.{u + 1}).IsInvertibleEdge
      ((toModules hone hunits hadm Φ hΦ hinert hsec).app _ e) := by
  have hq : InnerFibration PrLTensor.proj.{w, u} := PrLTensor.innerFibration_proj
  have hproj := congrArg (fun φ : spanDiagramsOver F toFinPtd ⟶ NFin.{u + 1} => φ.app _ e)
    (toModules_proj hone hunits hadm Φ hΦ hinert hsec)
  refine commutativeModulesOver.isInvertibleEdge_of_values _
    ((congrArg NFin.{u + 1}.IsInvertibleEdge hproj).mpr hp) fun s h ⟨T, hT⟩ => ?_
  let z : (Pairs F) _⦋1⦌ := ⟨(e, s), hproj.symm.trans h⟩
  have hval : commutativeModules.value
      ((toModules hone hunits hadm Φ hΦ hinert hsec).app _ e).1 s h =
        Φ.app _ ((push hone hadm).app _ z) := by
    refine congrArg (fun w => Φ.app _ ((push hone hadm).app _ w)) (Subtype.ext (Prod.ext ?_ rfl))
    exact SSet.yonedaEquiv.apply_symm_apply e
  rw [hval]
  have hpush : NFin.{u + 1}.IsInvertibleEdge ((proj F toFinPtd :
      spanDiagramsOver F toFinPtd ⟶ NFin.{u + 1}).app _ ((push hone hadm).app _ z)) := by
    change NFin.{u + 1}.IsInvertibleEdge (semiInertArrows.target.app _ s)
    rw [hT]
    exact (isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_id T)
  have hpi := isInvertibleEdge_lift hF hev hψ hΦ₀ hΦ hΦF ((push hone hadm).app _ z) hpush ?_
  · have : Quasicategory PrLTensor.{w, u} :=
      have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
      quasicategory_of_innerFibration PrLTensor.proj.{w, u}
    exact isCoCartesianEdge_of_isInvertibleEdge hq (Edge.mk' (Φ.app _ ((push hone hadm).app _ z)))
      hpi
  intro a b hab i j hij
  let D := e.1.1.1
  let φ := homOfLE hab
  let g := (arrows z).map ((SpanShape.lastFunctor 1).map φ)
  have hgi : g.hom.right i = some j := hij
  have hσ : ∀ x : SpanShape.{u} 1, FinPtd.IsSemiInert (pushArrow z x) := fun x =>
    ((arrows z).obj x.last).property.eqToHom_comp _
  change IsEquivalence (F.map ((constant (C := C) 1).map
    (insertMapEntry hone (D.map φ) (hσ a) (hσ b) g.hom.right (pushArrow_naturality z φ)
      i j hgi).op))
  have hiso : IsEquivalence (F.map ((constant (C := C) 1).map (𝟙 one).op)) := by
    have := hF ((constant (C := C) 1).obj (op one))
    exact isEquivalence_of_isIso _
  have hcomp : ∀ {P Q P' Q' : C} (hPQ : Q' = Q) (hP : P = P') (r : Q ⟶ P),
      IsEquivalence (F.map ((constant (C := C) 1).map r.op)) →
      IsEquivalence (F.map
        ((constant (C := C) 1).map (eqToHom hPQ ≫ r ≫ eqToHom hP).op)) := by
    rintro P Q _ _ rfl rfl r hr
    rwa [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  by_cases hsi : ∃ i₀, pushArrow z a i₀ = some i
  · obtain ⟨i₀, hi₀⟩ := hsi
    obtain ⟨i₁, hi₁, hi₁'⟩ := exists_preimage (D.map φ) g.hom.right
      (pushArrow_naturality z φ) hi₀ hgi
    refine (congrArg (fun r : insertEntry one (D.obj b) (pushArrow z b) j ⟶
        insertEntry one (D.obj a) (pushArrow z a) i =>
          IsEquivalence (F.map ((constant (C := C) 1).map r.op)))
      (insertMapEntry_eq hone (D.map φ) (hσ a) (hσ b) g.hom.right (pushArrow_naturality z φ)
        hi₀ hi₁ hi₁' hgi)).mpr ?_
    exact hcomp _ _ _ (hent hab i₀ i₁ hi₁)
  · have hg : FinPtd.IsInert g.hom.right := by
      refine FinPtd.isInert_map_of_hom (a := semiInertArrows.target.app _ s) ?_ _
      rw [hT]
      change FinPtd.IsInert ((T : ComposableArrows FinPtd.{u + 1} 0).map (𝟙 0))
      exact (congrArg FinPtd.IsInert
        ((T : ComposableArrows FinPtd.{u + 1} 0).map_id (0 : Fin 1))).mpr (FinPtd.isInert_id _)
    have := isIso_toFinPtd_map_leg e hp hab
    have hy : insertEntry one (D.obj b) (pushArrow z b) j = one :=
      insertEntry_eq_one one fun i' hi' => by
        obtain ⟨i₀, hi₀, -⟩ := FinPtd.isInert_of_isIso (toFinPtd.map (D.map φ)) i'
        have e' : (pushArrow z a i₀).bind g.hom.right =
            ((D.map φ).index i₀).bind (pushArrow z b) :=
          congrFun (pushArrow_naturality z φ) i₀
        rw [show (D.map φ).index i₀ = some i' from hi₀, Option.bind_some, hi'] at e'
        obtain ⟨k, hk, hgk⟩ := Option.bind_eq_some_iff.1 e'
        exact hsi ⟨i₀, (hg j).unique hgk hgi ▸ hk⟩
    have hx : insertEntry one (D.obj a) (pushArrow z a) i = one :=
      insertEntry_eq_one one fun i' hi' => hsi ⟨i', hi'⟩
    refine (congrArg (fun r : insertEntry one (D.obj b) (pushArrow z b) j ⟶
        insertEntry one (D.obj a) (pushArrow z a) i =>
      IsEquivalence (F.map ((constant (C := C) 1).map r.op))) ?_).mpr
      (hcomp hy hx.symm (𝟙 one) hiso)
    exact hom_insertEntry_ext hone hx _ _

end spanDiagramsOver

end InfinityCat

end
