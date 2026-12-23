import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.DiscreteTargets
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelsOfPoints

/-!
# Levels are pushouts on algebras of components

Let `s : X ⟶ V` be a map of prestacks, `LX` and `LV` levels of points and `e` an edge from the
value of `LV` at one point to the image of that of `LX`, universal among such edges.  Then on
algebras of components the square of `e`, the transformation of the levels it gives and a map from
the one-point set is a pushout: a pair of maps to a discrete algebra is realised by points over it,
and edges out of the levels are given by their composites from the one-point set.

## Main results

* `DerivedGeometry.SupportConditions.sends_componentAlgebras_map`,
  `DerivedGeometry.SupportConditions.sends_component`: the maps of levels and transformations.
* `DerivedGeometry.SupportConditions.isPushout_componentAlgebras`: the pushout.
* `DerivedGeometry.SupportConditions.ker_eq_map_of_isPushout`: kernels in a pushout of a
  surjection.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat
open InfinityCat.MapEdge (component)
open SSet.Truncated.HomotopyCategory (homMk)
open DerivedGeometry.tuplePower (SmallIndex singleton onePoint IsLevelDiagram)
open DerivedGeometry.Prestack (Sends discreteComponents)

noncomputable section

/-- **The initial point of a fibre product with an affine is universal** among the points with an
edge to their image. -/
theorem DerivedGeometry.pointFibreProduct.universal_of_isStronglyInitial {X Y : SSet.{u + 1}}
    [Quasicategory X] [Quasicategory Y] (f : X ⟶ Y) {v : Y _⦋0⦌}
    {c : (pointFibreProduct f v : SSet.{u + 1}) _⦋0⦌} (hc : IsStronglyInitial c)
    (e : Edge v (f.app (op ⦋0⦌) c.1.1)) (he : e.edge = pointFibreProduct.edge c) :
    (∀ (y : X _⦋0⦌) (d : Edge v (f.app (op ⦋0⦌) y)), ∃ g : Edge c.1.1 y,
      homMk e.toTruncated ≫ homMk (g.map f).toTruncated = homMk d.toTruncated) ∧
    ∀ (y : X _⦋0⦌) (g g' : Edge c.1.1 y),
      homMk e.toTruncated ≫ homMk (g.map f).toTruncated =
        homMk e.toTruncated ≫ homMk (g'.map f).toTruncated →
      homMk g.toTruncated = homMk g'.toTruncated := by
  let sl := altSlice.forget (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ Y)
  have hsl : leftFibrations sl := altSlice.leftFibrations_forget _
  let P := (pointFibreProduct f v).ι ≫ fst _ _
  let Q := (pointFibreProduct f v).ι ≫ snd _ _
  refine ⟨fun y d => ?_, fun y g g' h => ?_⟩
  · obtain ⟨D, hD, hDe⟩ := exists_slicePointEdge_eq d
    obtain ⟨G⟩ := hc.nonempty_edge ⟨(y, D), hD.symm⟩
    obtain ⟨t⟩ := nonempty_compStruct_slicePointEdge (G.map Q)
    exact ⟨G.map P, (TwoCells.nonempty_compStruct_iff e ((G.map P).map f) d).1
      ⟨t.ofEq he.symm G.edge.2.symm hDe⟩⟩
  · let i := altSlice.coconeVertexOf (p := (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ Y))
      (SSet.const v) v (SSet.comp_const _ _) (SSet.comp_const _ _)
    have hi : IsStronglyInitial i := HomInitial.isStronglyInitial_identity v
    -- the class of an edge from the identity
    have hcls : ∀ {u : (altSlice (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ Y)) _⦋0⦌} (a : Edge i u)
        {y : Y _⦋0⦌} (a' b : Edge v y), a'.edge = (forgetEdge a).edge →
        b.edge = (slicePointEdge u).edge → homMk a'.toTruncated = homMk b.toTruncated := by
      intro u a y a' b ha hb
      obtain ⟨t⟩ := nonempty_compStruct_slicePointEdge a
      exact (Category.id_comp _).symm.trans
        ((congrArg (· ≫ _) (SSet.Truncated.HomotopyCategory.homMk_id _).symm).trans
          ((TwoCells.nonempty_compStruct_iff (Edge.id _) a' b).1
            ⟨t.ofEq (tuplePower.slicePointEdge_identity_edge v) ha.symm hb.symm⟩))
    obtain ⟨D, E, hD, hE⟩ := hsl.exists_edge_lift c.1.2 ((g.map f).ofEq c.2 rfl)
    let eD : Edge v (f.app (op ⦋0⦌) y) := (slicePointEdge D).ofEq rfl hD
    obtain ⟨t⟩ := nonempty_compStruct_slicePointEdge E
    have hDe : homMk e.toTruncated ≫ homMk (g'.map f).toTruncated = homMk eD.toTruncated :=
      h.symm.trans ((TwoCells.nonempty_compStruct_iff e (g.map f) eD).1 ⟨t.ofEq he.symm hE rfl⟩)
    obtain ⟨ω⟩ := hi.nonempty_edge c.1.2
    obtain ⟨a⟩ := hi.nonempty_edge D
    let ω' : Edge v (f.app (op ⦋0⦌) c.1.1) :=
      (forgetEdge ω).ofEq (SSet.yonedaEquiv_const v) c.2.symm
    let a' : Edge v (f.app (op ⦋0⦌) y) := (forgetEdge a).ofEq (SSet.yonedaEquiv_const v) hD
    obtain ⟨τ⟩ := (TwoCells.nonempty_compStruct_iff ω' (g'.map f) a').2 (by
      rw [hcls ω ω' e rfl he, hcls a a' eD rfl rfl]
      exact hDe)
    obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := hsl.exists_triangle ω.edge a.edge τ.simplex
      (ω.src_eq.trans a.src_eq.symm) τ.d₂ τ.d₁
    let E' : Edge c.1.2 D := Edge.mk ((altSlice _).δ 0 σ)
      ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ).symm.trans
        ((congrArg ((altSlice _).δ 0) hσ₂).trans ω.tgt_eq))
      ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl σ).symm.trans
        ((congrArg ((altSlice _).δ 0) hσ₁).trans a.tgt_eq))
    have hE' : f.app (op ⦋1⦌) g'.edge = sl.app _ E'.edge :=
      τ.d₀.symm.trans ((congrArg (Y.δ 0) hσ.symm).trans (δ_naturality_apply sl 0 σ).symm)
    let G : Edge c (⟨(y, D), hD.symm⟩ : (pointFibreProduct f v : SSet.{u + 1}) _⦋0⦌) :=
      Edge.mk ⟨(g.edge, E.edge), hE.symm⟩
        (Subtype.ext (Prod.ext g.src_eq E.src_eq)) (Subtype.ext (Prod.ext g.tgt_eq E.tgt_eq))
    let G' : Edge c (⟨(y, D), hD.symm⟩ : (pointFibreProduct f v : SSet.{u + 1}) _⦋0⦌) :=
      Edge.mk ⟨(g'.edge, E'.edge), hE'⟩
        (Subtype.ext (Prod.ext g'.src_eq E'.src_eq)) (Subtype.ext (Prod.ext g'.tgt_eq E'.tgt_eq))
    obtain ⟨C⟩ := hc.nonempty_compStruct G (Edge.id _) G'
    exact (Category.comp_id _).symm.trans
      ((congrArg (_ ≫ ·) (SSet.Truncated.HomotopyCategory.homMk_id _).symm).trans
        ((TwoCells.nonempty_compStruct_iff g (Edge.id y) g').1
          ⟨(C.map P).ofEq rfl (congrArg Edge.edge (Edge.map_id _ P)) rfl⟩))

namespace DerivedGeometry.SupportConditions

variable {k : Type u} [Field k]

/-- An edge whose lifted map of algebras is `f` sends `f`. -/
theorem sends_of_lifted {W : Prestack k} {y z : W.points _⦋0⦌} {a : Edge y z}
    {P Q : CommAlgCat.{u} k} {f : P ⟶ Q}
    (h : (W.proj ≫ liftedPiZero k).app (op ⦋1⦌) a.edge =
      ComposableArrows.mk₁ (ULiftHom.up.{u, u + 1, u + 1}.map f)) : Sends a f :=
  (congrArg ((RelativeLocalization.nerveDownIso (CommAlgCat.{u} k)).hom.app (op ⦋1⦌)) h).trans
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The maps of the algebras of components of a diagram of points are those of its edges. -/
theorem sends_componentAlgebras_map {J : Type (u + 1)} [SmallCategory J] {W : Prestack k}
    (L : nerve J ⟶ W.points) {i j : J} (f : i ⟶ j) :
    Sends ((nerve.edgeMk f).map L) ((componentAlgebras (L ≫ W.proj)).map f) :=
  sends_of_lifted ((congrArg (fun F => F.app (op ⦋1⦌) (nerve.edgeMk f).edge)
    (nerveMap_componentAlgebras (L ≫ W.proj))).symm.trans (nerveMap_app_mk₁ _ f))

/-- The natural map of a transformation of points is that of its components. -/
theorem sends_component {J : Type (u + 1)} [SmallCategory J] {W : Prestack k}
    [Quasicategory W.points] {H : nerve J ⊗ Δ[1] ⟶ W.points} {L L' : nerve J ⟶ W.points}
    (u₀ : ι₀ ≫ H = L) (u₁ : ι₁ ≫ H = L') {θ θ' : nerve J ⟶ animatedAlgebras k}
    {η : componentAlgebras θ ⟶ componentAlgebras θ'}
    (hη : InfinityCat.nerveHomotopy (Functor.whiskerRight η ULiftHom.up.{u, u + 1, u + 1}) =
      H ≫ W.proj ≫ liftedPiZero k) (j : J) :
    Sends (component H u₀ u₁ (nerveEquiv.symm j)) (η.app j) :=
  sends_of_lifted (mk₁_app_eq (u₀ := u₀) (u₁ := u₁) hη j rfl).symm

/-- In a pushout of algebras along a surjection the kernel generates the kernel. -/
theorem ker_eq_map_of_isPushout {A B C D : CommAlgCat.{u} k} {i : A ⟶ B} {j : A ⟶ C} {i' : B ⟶ D}
    {j' : C ⟶ D} (h : IsPushout i j i' j') (hi : Function.Surjective i.hom) :
    RingHom.ker j'.hom = (RingHom.ker i.hom).map j.hom := by
  let J : Ideal C := (RingHom.ker i.hom).map j.hom
  have hle : RingHom.ker i.hom ≤
      RingHom.ker ((Ideal.Quotient.mkₐ k J).comp j.hom) := fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ha)
  let α : B →ₐ[k] C ⧸ J := AlgHom.liftOfSurjective i.hom hi _ hle
  let α' : B ⟶ CommAlgCat.of k (C ⧸ J) := CommAlgCat.ofHom α
  let q : C ⟶ CommAlgCat.of k (C ⧸ J) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k J)
  have hα : i ≫ α' = j ≫ q :=
    CommAlgCat.hom_ext (AlgHom.liftOfSurjective_comp i.hom hi _ hle)
  refine le_antisymm (fun c hc => ?_) (Ideal.map_le_iff_le_comap.2 fun a ha => ?_)
  · refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
    have e := congrArg (fun f : C ⟶ CommAlgCat.of k (C ⧸ J) => f.hom c) (h.inr_desc α' q hα)
    refine e.symm.trans ?_
    change (h.desc α' q hα).hom (j'.hom c) = 0
    rw [show j'.hom c = 0 from hc, map_zero]
  · change j'.hom (j.hom a) = 0
    have e := congrArg (fun f : A ⟶ D => f.hom a) h.w
    exact e.symm.trans ((congrArg i'.hom ha).trans (map_zero _))

variable {X V : Prestack k} [Quasicategory X.points] [Quasicategory V.points] (s : X ⟶ V)
  {LX : nerve SmallIndex.{u} ⟶ X.points} {LV : nerve SmallIndex.{u} ⟶ V.points}
  (hX : IsLevelDiagram LX) (hV : IsLevelDiagram LV)
  (e : Edge (LV.app (op ⦋0⦌) onePoint) ((LX ≫ Prestack.Hom.points s).app (op ⦋0⦌) onePoint))
  (hex : ∀ (y : X.points _⦋0⦌)
    (d : Edge (LV.app (op ⦋0⦌) onePoint) ((Prestack.Hom.points s).app (op ⦋0⦌) y)),
    ∃ g : Edge (LX.app (op ⦋0⦌) onePoint) y,
      homMk e.toTruncated ≫ homMk (g.map (Prestack.Hom.points s)).toTruncated =
        homMk d.toTruncated)
  (huniq : ∀ (y : X.points _⦋0⦌) (g g' : Edge (LX.app (op ⦋0⦌) onePoint) y),
    homMk e.toTruncated ≫ homMk (g.map (Prestack.Hom.points s)).toTruncated =
      homMk e.toTruncated ≫ homMk (g'.map (Prestack.Hom.points s)).toTruncated →
    homMk g.toTruncated = homMk g'.toTruncated)
  {T : SmallIndex.{u}}
  (eT : Edge (LV.app (op ⦋0⦌) (nerveEquiv.symm T))
    ((LX ≫ Prestack.Hom.points s).app (op ⦋0⦌) (nerveEquiv.symm T)))
  (sq : ∀ θ : singleton ⟶ T, homMk e.toTruncated ≫
      homMk (((nerve.edgeMk θ).map LX).map (Prestack.Hom.points s)).toTruncated =
    homMk ((nerve.edgeMk θ).map LV).toTruncated ≫ homMk eT.toTruncated)
  (θ : singleton ⟶ T) {A B C D R : CommAlgCat.{u} k}
  {i : A ⟶ B} {j : A ⟶ C} {i' : B ⟶ D} {j' : C ⟶ D} (he : Sends e i)
  (hj : Sends ((nerve.edgeMk θ).map LV) j) (hi' : Sends ((nerve.edgeMk θ).map LX) i')
  (hj' : Sends eT j')

include hX hV hex huniq sq he hj hi' hj' in
/-- Compatible maps to a discrete algebra extend to the level. -/
theorem exists_desc (α : B ⟶ discreteComponents R) (β : C ⟶ discreteComponents R)
    (h : i ≫ α = j ≫ β) : ∃ ψ : D ⟶ discreteComponents R, i' ≫ ψ = α ∧ j' ≫ ψ = β := by
  let S := Prestack.Hom.points s
  let M := SSet.Truncated.mapHomotopyCategory ((SSet.truncation 2).map S)
  have hM : ∀ {x y z : X.points _⦋0⦌} {a : Edge x y} {b : Edge y z} {c : Edge x z},
      homMk a.toTruncated ≫ homMk b.toTruncated = homMk c.toTruncated →
        homMk (a.map S).toTruncated ≫ homMk (b.map S).toTruncated =
          homMk (c.map S).toTruncated :=
    fun h => (M.map_comp _ _).symm.trans (congrArg M.map h)
  obtain ⟨y, hy, g, hg⟩ := Prestack.exists_edge_sends hi'.source α
  obtain ⟨z, hz, d, hd⟩ := Prestack.exists_edge_sends hj'.source β
  have hy' : V.proj.app (op ⦋0⦌) (S.app (op ⦋0⦌) y) = discreteVertex R :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Prestack.Hom.points_proj s) (op ⦋0⦌))
      y).trans hy
  obtain ⟨c₁, hc₁⟩ := TwoCells.exists_homMk_eq
    (homMk ((nerve.edgeMk θ).map LV).toTruncated ≫ homMk d.toTruncated)
  obtain ⟨c₂, hc₂⟩ := TwoCells.exists_homMk_eq
    (homMk e.toTruncated ≫ homMk (g.map S).toTruncated)
  have s₁ : Sends c₁ (j ≫ β) := hj.comp hd hc₁.symm
  have s₂ : Sends c₂ (j ≫ β) := h ▸ he.comp (hg.map s) hc₂.symm
  obtain ⟨w, hw, hwc⟩ := Prestack.exists_vertical_comp hz hy' c₁ c₂ s₁ s₂
  obtain ⟨d', hd'⟩ := TwoCells.exists_homMk_eq (homMk d.toTruncated ≫ homMk w.toTruncated)
  have sd' : Sends d' β := by
    have := hd.comp (Prestack.sends_id_of_vertical hz hw) hd'.symm
    rwa [Category.comp_id] at this
  have hgd : ∀ θ : singleton ⟶ T, ∃ g : Edge (LX.app (op ⦋0⦌) onePoint) y,
      homMk e.toTruncated ≫ homMk (g.map S).toTruncated =
        homMk ((nerve.edgeMk θ).map LV).toTruncated ≫ homMk d'.toTruncated := fun θ' => by
    obtain ⟨dd, hdd⟩ := TwoCells.exists_homMk_eq
      (homMk ((nerve.edgeMk θ').map LV).toTruncated ≫ homMk d'.toTruncated)
    obtain ⟨g, hg⟩ := hex y dd
    exact ⟨g, hg.trans hdd⟩
  choose gs hgs using hgd
  obtain ⟨G, hG⟩ := hX.exists_edge T y gs
  obtain ⟨t, ht⟩ := TwoCells.exists_homMk_eq
    (homMk eT.toTruncated ≫ homMk (G.map S).toTruncated)
  have htd : homMk t.toTruncated = homMk d'.toTruncated := hV.homMk_ext T _ t d' fun θ' =>
    (congrArg (_ ≫ ·) ht).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (sq θ').symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (hM (hG θ'))).trans (hgs θ')))))
  have hgθ : homMk (gs θ).toTruncated = homMk g.toTruncated := huniq y _ _
    ((hgs θ).trans ((congrArg (_ ≫ ·) hd').trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hc₁.symm).trans (hwc.trans hc₂)))))
  obtain ⟨ψ, hψ⟩ := Prestack.exists_sends G hi'.target (Prestack.piZero_of_discreteVertex hy)
  exact ⟨ψ, (hi'.comp hψ ((hG θ).trans hgθ)).unique hg,
    (hj'.comp (hψ.map s) (ht.symm.trans htd)).unique sd'⟩

include hX huniq sq hi' hj' in
/-- The extension is unique. -/
theorem desc_unique {ψ₁ ψ₂ : D ⟶ discreteComponents R} (h : i' ≫ ψ₁ = i' ≫ ψ₂)
    (h' : j' ≫ ψ₁ = j' ≫ ψ₂) : ψ₁ = ψ₂ := by
  let S := Prestack.Hom.points s
  let M := SSet.Truncated.mapHomotopyCategory ((SSet.truncation 2).map S)
  have hM : ∀ {x y z : X.points _⦋0⦌} {a : Edge x y} {b : Edge y z} {c : Edge x z},
      homMk a.toTruncated ≫ homMk b.toTruncated = homMk c.toTruncated →
        homMk (a.map S).toTruncated ≫ homMk (b.map S).toTruncated =
          homMk (c.map S).toTruncated :=
    fun h => (M.map_comp _ _).symm.trans (congrArg M.map h)
  obtain ⟨y₁, hy₁, G₁, hG₁⟩ := Prestack.exists_edge_sends hi'.target ψ₁
  obtain ⟨y, hy, G', hG'⟩ := Prestack.exists_edge_sends hi'.target ψ₂
  let b := (nerve.edgeMk θ).map LX
  obtain ⟨g₁, hg₁⟩ := TwoCells.exists_homMk_eq (homMk b.toTruncated ≫ homMk G₁.toTruncated)
  obtain ⟨g', hg'⟩ := TwoCells.exists_homMk_eq (homMk b.toTruncated ≫ homMk G'.toTruncated)
  obtain ⟨u, hu, hgu⟩ := Prestack.exists_vertical_comp hy₁ hy g₁ g'
    (h ▸ hi'.comp hG₁ hg₁.symm) (hi'.comp hG' hg'.symm)
  obtain ⟨G, hGu⟩ := TwoCells.exists_homMk_eq (homMk G₁.toTruncated ≫ homMk u.toTruncated)
  have hG : Sends G ψ₁ := by
    have := hG₁.comp (Prestack.sends_id_of_vertical hy₁ hu) hGu.symm
    rwa [Category.comp_id] at this
  have hb : homMk b.toTruncated ≫ homMk G.toTruncated = homMk g'.toTruncated :=
    (congrArg (_ ≫ ·) hGu).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hg₁.symm).trans hgu))
  obtain ⟨t, ht⟩ := TwoCells.exists_homMk_eq
    (homMk eT.toTruncated ≫ homMk (G.map S).toTruncated)
  obtain ⟨t', ht'⟩ := TwoCells.exists_homMk_eq
    (homMk eT.toTruncated ≫ homMk (G'.map S).toTruncated)
  have hy' : V.proj.app (op ⦋0⦌) (S.app (op ⦋0⦌) y) = discreteVertex R :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Prestack.Hom.points_proj s) (op ⦋0⦌))
      y).trans hy
  have htt : homMk t.toTruncated = homMk t'.toTruncated := by
    refine Prestack.homMk_eq_of_comp_eq hy' ((nerve.edgeMk θ).map LV) t t'
      (hj'.comp (hG.map s) ht.symm) (h' ▸ hj'.comp (hG'.map s) ht'.symm) ?_
    exact (congrArg (_ ≫ ·) ht).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (sq θ).symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) ((hM hb).trans (hM hg'.symm).symm)).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (sq θ)).trans
            ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ht'.symm))))))))
  have hGG : homMk G.toTruncated = homMk G'.toTruncated := hX.homMk_ext T y G G' fun θ' => by
    obtain ⟨a, ha⟩ := TwoCells.exists_homMk_eq
      (homMk ((nerve.edgeMk θ').map LX).toTruncated ≫ homMk G.toTruncated)
    obtain ⟨a', ha'⟩ := TwoCells.exists_homMk_eq
      (homMk ((nerve.edgeMk θ').map LX).toTruncated ≫ homMk G'.toTruncated)
    refine ha.symm.trans ((huniq y a a' ?_).trans ha')
    exact (congrArg (_ ≫ ·) (hM ha.symm).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (sq θ')).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (ht.symm.trans (htt.trans ht'))).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (sq θ').symm).trans
            ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hM ha'.symm)))))))))
  exact hG.unique (hG'.of_homMk_eq hGG.symm)

include hX hV hex huniq in
/-- **Levels are pushouts.**  The square of the natural map of the transformation with component
`e` and of a map from the one-point set is a pushout of algebras. -/
theorem isPushout_componentAlgebras {H : nerve SmallIndex.{u} ⊗ Δ[1] ⟶ V.points}
    (u₀ : ι₀ ≫ H = LV) (u₁ : ι₁ ≫ H = LX ≫ Prestack.Hom.points s)
    (hH : homMk (component H u₀ u₁ onePoint).toTruncated = homMk e.toTruncated)
    {ε : componentAlgebras (LV ≫ V.proj) ⟶ componentAlgebras (LX ≫ X.proj)}
    (hε : InfinityCat.nerveHomotopy (Functor.whiskerRight ε ULiftHom.up.{u, u + 1, u + 1}) =
      H ≫ V.proj ≫ liftedPiZero k) :
    IsPushout (ε.app singleton) ((componentAlgebras (LV ≫ V.proj)).map θ)
      ((componentAlgebras (LX ≫ X.proj)).map θ) (ε.app T) := by
  have he : Sends e (ε.app singleton) := (sends_component u₀ u₁ hε singleton).of_homMk_eq hH
  have sq : ∀ θ : singleton ⟶ T, homMk e.toTruncated ≫
      homMk (((nerve.edgeMk θ).map LX).map (Prestack.Hom.points s)).toTruncated =
        homMk ((nerve.edgeMk θ).map LV).toTruncated ≫
          homMk (component H u₀ u₁ (nerveEquiv.symm T)).toTruncated := fun θ' =>
    (congrArg (· ≫ _) hH.symm).trans (homMk_component_square H u₀ u₁ (nerve.edgeMk θ'))
  have hj := sends_componentAlgebras_map LV θ
  have hi' := sends_componentAlgebras_map LX θ
  have hj' := sends_component u₀ u₁ hε T
  have exs : ∀ c : PushoutCocone (ε.app singleton) ((componentAlgebras (LV ≫ V.proj)).map θ),
      ∃ ψ : (componentAlgebras (LX ≫ X.proj)).obj T ⟶ c.pt,
        (componentAlgebras (LX ≫ X.proj)).map θ ≫ ψ = c.inl ∧ ε.app T ≫ ψ = c.inr := by
    intro c
    obtain ⟨ψ, h₁, h₂⟩ := exists_desc s hX hV e hex huniq _ sq θ he hj hi' hj' (R := c.pt)
      (c.inl ≫ (discreteRingIso c.pt).inv) (c.inr ≫ (discreteRingIso c.pt).inv)
      (by rw [← Category.assoc, c.condition, Category.assoc])
    exact ⟨ψ ≫ (discreteRingIso c.pt).hom,
      by rw [← Category.assoc, h₁, Category.assoc, Iso.inv_hom_id, Category.comp_id],
      by rw [← Category.assoc, h₂, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩
  choose ψ hψ₁ hψ₂ using exs
  refine ⟨⟨(ε.naturality θ).symm⟩, ⟨PushoutCocone.IsColimit.mk _ ψ hψ₁ hψ₂ fun c m h₁ h₂ => ?_⟩⟩
  refine (cancel_mono (discreteRingIso c.pt).inv).1
    (desc_unique s hX e huniq _ sq θ hi' hj' ?_ ?_)
  · rw [← Category.assoc, ← Category.assoc, h₁, hψ₁]
  · rw [← Category.assoc, ← Category.assoc, h₂, hψ₂]

end DerivedGeometry.SupportConditions
