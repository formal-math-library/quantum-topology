/-
Left fibrations with initial objects.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.LeftFibration
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Good
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant

/-!
# Left fibrations with initial objects

A left fibration, a coCartesian fibration all of whose edges are coCartesian, reflects invertible
edges.  Two lifts of a map that agree on a part onto which the source contracts are naturally
equivalent.  So a left fibration with a strongly initial object is determined by it: a map of such
fibrations over an equivalence that keeps initial objects is an equivalence.

## Main results

* `InfinityCat.isInvertibleEdge_of_coCartesian`
* `InfinityCat.exists_homotopy_of_contraction`
* `InfinityCat.isEquivalence_of_isStronglyInitial`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {A A₀ : SSet.{u}} {U : A ⟶ A₀}

/-- For a map all of whose edges are coCartesian an edge over an invertible edge has a right
inverse over an inverse. -/
theorem exists_compStruct_of_coCartesian (hall : ∀ e, IsCoCartesianEdge U e) {x y : A _⦋0⦌}
    (e : Edge x y) {g : Edge (U.app _ y) (U.app _ x)}
    (c : Edge.CompStruct (e.map U) g (Edge.id (U.app _ x))) :
    ∃ g' : Edge y x, g'.map U = g ∧ Nonempty (Edge.CompStruct e g' (Edge.id x)) := by
  obtain ⟨σ, h₂, h₁, hσ⟩ := (hall e.edge).exists_two_simplex (Edge.id x).edge
    ((Edge.id x).src_eq.trans e.src_eq.symm) c.simplex c.d₂
    (c.d₁.trans (congrArg Edge.edge (Edge.map_id x U)).symm)
  have hs : A.δ 1 (A.δ 0 σ) = y := by
    rw [show A.δ 1 (A.δ 0 σ) = A.δ 0 (A.δ 2 σ) from
      (SSet.δ_comp_δ_apply (i := 0) (j := 1) (by decide) σ).symm, h₂, e.tgt_eq]
  have ht : A.δ 0 (A.δ 0 σ) = x := by
    rw [show A.δ 0 (A.δ 0 σ) = A.δ 0 (A.δ 1 σ) from
      (SSet.δ_comp_δ_apply (i := 0) (j := 0) (by decide) σ).symm, h₁, (Edge.id x).tgt_eq]
  refine ⟨Edge.mk (A.δ 0 σ) hs ht, Edge.ext ?_, ⟨Edge.CompStruct.mk σ h₂ rfl h₁⟩⟩
  exact (δ_naturality_apply U 0 σ).trans ((congrArg (A₀.δ 0) hσ).trans c.d₀)

/-- For a map all of whose edges are coCartesian an edge over an invertible edge is invertible. -/
theorem isInvertibleEdge_of_coCartesian [Quasicategory A] [Quasicategory A₀]
    (hall : ∀ e, IsCoCartesianEdge U e) {x y : A _⦋0⦌} (e : Edge x y)
    (he : IsInvertibleEdge (e.map U)) : IsInvertibleEdge e := by
  obtain ⟨I⟩ := (isInvertibleEdge_iff_isEquivalenceEdge _).1 he
  obtain ⟨g', hg', ⟨c⟩⟩ := exists_compStruct_of_coCartesian hall e I.homInvId
  obtain ⟨e', -, ⟨c'⟩⟩ := exists_compStruct_of_coCartesian hall g' (g := e.map U)
    (hg' ▸ I.invHomId)
  have hg'' : IsInvertibleEdge g' := ⟨e', e, ⟨c'⟩, ⟨c⟩⟩
  rw [isInvertibleEdge_iff_isEquivalenceEdge, Canon.isEquivalenceEdge_iff_isIso_homMk] at hg'' ⊢
  exact IsIso.of_isIso_fac_right (h := 𝟙 _) c.toTruncated.homotopyCategory₂_fac

/-- A natural transformation over an invertible one is invertible. -/
theorem isInvertibleTransformation_of_coCartesian [Quasicategory A] [Quasicategory A₀]
    (hall : ∀ e, IsCoCartesianEdge U e) {Z : SSet.{u}} {h : Z ⊗ Δ[1] ⟶ A}
    (hh : IsInvertibleTransformation (h ≫ U)) : IsInvertibleTransformation h := fun k =>
  isInvertibleEdge_of_coCartesian hall _
    (isInvertibleEdge_of_edge_eq
      (f := Edge.mk' (SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ h ≫ U)))
      (by rw [← Category.assoc]; exact (SSet.yonedaEquiv_comp _ U).trans rfl) (hh k))

/-- The exchange of two factors `Δ[1]`. -/
def swapEnds (Z : SSet.{u}) : (Z ⊗ Δ[1]) ⊗ Δ[1] ⟶ (Z ⊗ Δ[1]) ⊗ Δ[1] :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)

/-- Two lifts of a map along a left fibration that agree on a part `L`, onto which their source
contracts, are joined by a homotopy of lifts constant on `L`. -/
theorem exists_homotopy_of_contraction (hU : IsCoCartesianFibration U)
    (hall : ∀ e, IsCoCartesianEdge U e) {Z : SSet.{u}} (L : Z.Subcomplex) (c : Z ⊗ Δ[1] ⟶ Z)
    (r : Z ⟶ (L : SSet.{u})) (hc₀ : ι₀ ≫ c = r ≫ L.ι) (hc₁ : ι₁ ≫ c = 𝟙 Z)
    (hcL : ∀ d (l : Z.obj d) (t : (Δ[1] : SSet.{u}).obj d), l ∈ L.obj d → c.app d (l, t) ∈ L.obj d)
    {g g' : Z ⟶ A} (hL : L.ι ≫ g = L.ι ≫ g') (hb : g ≫ U = g' ≫ U) :
    ∃ h : Z ⊗ Δ[1] ⟶ A, ι₀ ≫ h = g ∧ ι₁ ≫ h = g' ∧ h ≫ U = fst _ _ ≫ g ≫ U ∧
      L.ι ▷ Δ[1] ≫ h = fst _ _ ≫ L.ι ≫ g := by
  have hL' : ∀ d (l : Z.obj d), l ∈ L.obj d → g.app d l = g'.app d l := fun d l hl =>
    congrArg (fun φ : (L : SSet.{u}) ⟶ A => φ.app d ⟨l, hl⟩) hL
  have hc₀' : ∀ d (z : Z.obj d), c.app d (z, endSimplex d 0) = (r.app d z).1 := fun d z =>
    congrArg (fun φ : Z ⟶ Z => φ.app d z) hc₀
  have hc₁' : ∀ d (z : Z.obj d), c.app d (z, endSimplex d 1) = z := fun d z =>
    congrArg (fun φ : Z ⟶ Z => φ.app d z) hc₁
  let S : (Z ⊗ Δ[1]).Subcomplex := L.preimage (fst Z Δ[1])
  obtain ⟨f, hf₀, hf₁, hfS⟩ := exists_glueEnds S (fst _ _ ≫ S.ι ≫ c ≫ g) (c ≫ g) (c ≫ g')
    (by rw [ι₀_fst_assoc]) (by
      rw [ι₁_fst_assoc]
      ext d ⟨⟨l, t⟩, hl⟩
      exact hL' d _ (hcL d l t hl))
  let L' : (Z ⊗ Δ[1]).Subcomplex := L.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let τ : (L' : SSet.{u}) ⊗ Δ[1] ⟶
      (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) :=
    Subcomplex.lift (L'.ι ▷ Δ[1] ≫ swapEnds Z) (by
      rintro d _ ⟨⟨⟨⟨z, s⟩, hzs⟩, t⟩, rfl⟩
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hzs with h | h
      · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h)
      · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))
  have hG₀ : ∀ d (w : (L' : SSet.{u}).obj d) (t : (Δ[1] : SSet.{u}).obj d),
      U.app d ((τ ≫ f).app d (w, t)) = U.app d (g.app d (c.app d (w.1.1, t))) := by
    rintro d ⟨⟨z, s⟩, hzs⟩ t
    have hb' : ∀ y, U.app d (g'.app d y) = U.app d (g.app d y) := fun y =>
      (congrArg (fun φ : Z ⟶ A₀ => φ.app d y) hb).symm
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hzs with h | h
    · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary h
      fin_cases i
      · exact congrArg (fun y => U.app d y) (hf₀ d _ rfl)
      · exact (congrArg (fun y => U.app d y) (hf₁ d _ rfl)).trans (hb' _)
    · exact congrArg (fun y => U.app d y) (hfS d (τ.app d (⟨(z, s), hzs⟩, t)) h)
  obtain ⟨G, hG, hGU, hGL⟩ := hU.exists_lift_cylinder hall L' (fst _ _ ≫ r ≫ L.ι ≫ g)
    (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ c ≫ g ≫ U) (τ ≫ f)
    (by
      ext d ⟨z, s⟩
      exact congrArg (fun y => U.app d (g.app d y)) (hc₀' d z))
    (by ext d ⟨w, t⟩; exact hG₀ d w t)
    (by
      ext d ⟨⟨z, s⟩, hzs⟩
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hzs with h | h
      · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary h
        fin_cases i
        · exact (hf₀ d _ rfl).trans (congrArg (fun y => g.app d y) (hc₀' d z))
        · exact (hf₁ d _ rfl).trans ((congrArg (fun y => g'.app d y) (hc₀' d z)).trans
            (hL' d _ (r.app d z).2).symm)
      · exact (hfS d (τ.app d (⟨(z, s), hzs⟩, endSimplex d 0)) h).trans
          (congrArg (fun y => g.app d y) (hc₀' d z)))
  have hGL' : ∀ d (w : (L' : SSet.{u}).obj d) (t : (Δ[1] : SSet.{u}).obj d),
      G.app d (w.1, t) = (τ ≫ f).app d (w, t) := fun d w t =>
    congrArg (fun φ : (L' : SSet.{u}) ⊗ Δ[1] ⟶ A => φ.app d (w, t)) hGL
  have hend : ∀ d (i : Fin 2) (z : Z.obj d), (z, endSimplex d i) ∈ L'.obj d := fun d i z =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  refine ⟨ι₁ ≫ G, ?_, ?_, ?_, ?_⟩
  · ext d z
    exact (hGL' d ⟨_, hend d 0 z⟩ _).trans ((hf₀ d _ rfl).trans
      (congrArg (fun y => g.app d y) (hc₁' d z)))
  · ext d z
    exact (hGL' d ⟨_, hend d 1 z⟩ _).trans ((hf₁ d _ rfl).trans
      (congrArg (fun y => g'.app d y) (hc₁' d z)))
  · rw [Category.assoc, hGU]
    ext d ⟨z, s⟩
    exact congrArg (fun y => U.app d (g.app d y)) (hc₁' d z)
  · ext d ⟨⟨z, hz⟩, s⟩
    let w : (L' : SSet.{u}).obj d := ⟨(z, s), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hz)⟩
    exact (hGL' d w _).trans ((hfS d (τ.app d (w, endSimplex d 1)) hz).trans
      (congrArg (fun y => g.app d y) (hc₁' d z)))

/-- A simplicial set contracts onto a strongly initial vertex. -/
theorem IsStronglyInitial.exists_contraction_ofSimplex {B : SSet.{u}} {b : B _⦋0⦌}
    (hb : IsStronglyInitial b) :
    ∃ c : B ⊗ Δ[1] ⟶ B, ι₀ ≫ c = const b ∧ ι₁ ≫ c = 𝟙 B ∧
      (Subcomplex.ofSimplex b).ι ▷ Δ[1] ≫ c = fst _ _ ≫ (Subcomplex.ofSimplex b).ι := by
  let L : B.Subcomplex := Subcomplex.ofSimplex b
  have hL : L.ι = const b := by
    ext d x
    exact congrArg Subtype.val (congrArg (fun φ => φ.app d x)
      (hom_ext_ofSimplex_vertex b (𝟙 _) (const ⟨b, Subcomplex.mem_ofSimplex_obj b⟩)))
  obtain ⟨f, hf₀, hf₁, hfL⟩ := exists_glueEnds L (fst _ _ ≫ L.ι) (const b) (𝟙 B)
    (by rw [ι₀_fst_assoc, comp_const, hL]) (by rw [ι₁_fst_assoc, Category.comp_id])
  obtain ⟨c, hc⟩ := hb.exists_extension (L.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex))
    (fun w => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))) f
    (fun n w _ hw => by
      refine (hf₀ _ _ ?_).trans (const_app_zero b _)
      refine stdSimplex.ext _ _ fun j => ?_
      change (stdSimplex.objEquiv w.2).toOrderHom 0 = 0
      by_contra h₁
      refine hw ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl fun hsurj => ?_))
      obtain ⟨i, hi⟩ := hsurj 0
      have hle : (stdSimplex.objEquiv w.2).toOrderHom 0 ≤ (stdSimplex.objEquiv w.2).toOrderHom i :=
        (stdSimplex.objEquiv w.2).toOrderHom.monotone (Fin.zero_le _)
      exact h₁ (Fin.le_zero_iff.1 (hle.trans_eq hi)))
  have hc' : ∀ d w (hw : w ∈ (L.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d),
      c.app d w = f.app d ⟨w, hw⟩ := fun d w hw => congrArg (fun φ => φ.app d ⟨w, hw⟩) hc
  have hend : ∀ d (i : Fin 2) (z : B.obj d),
      (z, endSimplex d i) ∈ (L.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d :=
    fun d i z => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  refine ⟨c, ?_, ?_, ?_⟩
  · ext d z
    exact (hc' d _ (hend d 0 z)).trans (hf₀ d _ rfl)
  · ext d z
    exact (hc' d _ (hend d 1 z)).trans (hf₁ d _ rfl)
  · ext d ⟨⟨z, hz⟩, s⟩
    exact (hc' d _ ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hz))).trans (hfL d _ hz)

section Initial

variable {B : SSet.{u}} {b : B _⦋0⦌} (hU : IsCoCartesianFibration U)
  (hall : ∀ e, IsCoCartesianEdge U e)

include hU hall

/-- A map into the base of a left fibration lifts, with any value over a strongly initial
vertex. -/
theorem IsStronglyInitial.exists_lift (hb : IsStronglyInitial b) (g₀ : B ⟶ A₀) (a : A _⦋0⦌)
    (ha : U.app _ a = g₀.app _ b) : ∃ g : B ⟶ A, g ≫ U = g₀ ∧ g.app _ b = a := by
  obtain ⟨c, hc₀, hc₁, hcb⟩ := hb.exists_contraction_ofSimplex
  have hι : (Subcomplex.ofSimplex b).ι = const b := by
    ext d x
    exact congrArg Subtype.val (congrArg (fun φ => φ.app d x)
      (hom_ext_ofSimplex_vertex b (𝟙 _) (const ⟨b, Subcomplex.mem_ofSimplex_obj b⟩)))
  obtain ⟨G, -, hG, hGb⟩ := hU.exists_lift_cylinder hall (Subcomplex.ofSimplex b) (const a)
    (c ≫ g₀) (const a) (by rw [reassoc_of% hc₀, const_comp, const_comp, ha])
    (by
      rw [reassoc_of% hcb, hι, const_comp, ha]
      exact ((congrArg (fst _ _ ≫ ·) (const_comp b g₀)).trans (comp_const _ _)).symm)
    (by rw [comp_const, comp_const])
  refine ⟨ι₁ ≫ G, by rw [Category.assoc, hG, reassoc_of% hc₁], ?_⟩
  exact (congrArg (fun φ : (Subcomplex.ofSimplex b : SSet.{u}) ⊗ Δ[1] ⟶ A =>
    φ.app (op ⦋0⦌) (⟨b, Subcomplex.mem_ofSimplex_obj b⟩, stdSimplex.obj₀Equiv.symm 1)) hGb).trans
      (const_app_zero a _)

/-- Two lifts with the same value at a strongly initial vertex are naturally equivalent. -/
theorem IsStronglyInitial.areNaturallyEquivalent_of_lifts [Quasicategory A] [Quasicategory A₀]
    (hb : IsStronglyInitial b) {g g' : B ⟶ A} (hg : g ≫ U = g' ≫ U)
    (hgb : g.app _ b = g'.app _ b) : AreNaturallyEquivalent g g' := by
  obtain ⟨c, hc₀, hc₁, hcb⟩ := hb.exists_contraction_ofSimplex
  obtain ⟨h, h₀, h₁, hhU, -⟩ := exists_homotopy_of_contraction hU hall (Subcomplex.ofSimplex b) c
    (const ⟨b, Subcomplex.mem_ofSimplex_obj b⟩)
    (by ext d z; exact congrArg (fun φ => φ.app d z) hc₀) hc₁
    (fun d l t hl => by
      have : c.app d (l, t) = l := congrArg (fun φ => φ.app d (⟨l, hl⟩, t)) hcb
      rwa [this])
    (by
      ext d ⟨x, hx⟩
      obtain ⟨φ, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff b x).1 hx
      exact (NatTrans.naturality_apply g φ.op b).trans ((congrArg (fun y => A.map φ.op y) hgb).trans
        (NatTrans.naturality_apply g' φ.op b).symm)) hg
  refine ⟨h, h₀, h₁, isInvertibleTransformation_of_coCartesian hall fun k => ?_⟩
  exact isInvertibleEdge_of_edge_eq (f := Edge.id ((g ≫ U).app _ k))
    (by rw [hhU]; exact (component_fst_comp (g ≫ U) k).symm) (isInvertibleEdge_id _)

omit hU hall in
/-- A map naturally equivalent to one with a strongly initial value has one. -/
theorem IsStronglyInitial.of_areNaturallyEquivalent [Quasicategory A] {f f' : B ⟶ A}
    (h : AreNaturallyEquivalent f f') (hf : IsStronglyInitial (f.app _ b)) :
    IsStronglyInitial (f'.app _ b) := by
  obtain ⟨H, rfl, rfl, hH⟩ := h
  obtain ⟨I⟩ := (isInvertibleEdge_iff_isEquivalenceEdge _).1 (hH b)
  rw [← δ_one_component H b] at hf
  exact (δ_zero_component H b) ▸ hf.of_invStruct I

end Initial

/-- A map of left fibrations over an equivalence of quasicategories that sends a strongly initial
object to one is an equivalence. -/
theorem isEquivalence_of_isStronglyInitial [Quasicategory A] [Quasicategory A₀] {B B₀ : SSet.{u}}
    [Quasicategory B] [Quasicategory B₀] {W : B ⟶ B₀} (hU : IsCoCartesianFibration U)
    (hUall : ∀ e, IsCoCartesianEdge U e) (hW : IsCoCartesianFibration W)
    (hWall : ∀ e, IsCoCartesianEdge W e) {P₀ : A₀ ⟶ B₀} (hP₀ : IsEquivalence P₀) (P : A ⟶ B)
    (hP : P ≫ W = U ≫ P₀) {a : A _⦋0⦌} (ha : IsStronglyInitial a)
    (hPa : IsStronglyInitial (P.app _ a)) : IsEquivalence P := by
  obtain ⟨-, -, G, hη, hε⟩ := hP₀
  -- the unit lifts
  obtain ⟨η, hη₀, hη₁, hηi⟩ := hη
  obtain ⟨Θ, hΘU, hΘ₀, -⟩ := hU.exists_coCartesian_homotopy (𝟙 A) (U ▷ Δ[1] ≫ η)
    (by rw [ι₀_comp_assoc, hη₀, Category.comp_id, Category.id_comp])
  let e : A ⟶ A := ι₁ ≫ Θ
  have he : AreNaturallyEquivalent (𝟙 A) e :=
    ⟨Θ, hΘ₀, rfl, isInvertibleTransformation_of_coCartesian hUall fun k => by
      refine isInvertibleEdge_of_edge_eq
        (f := Edge.mk' (SSet.yonedaEquiv (lift (const (U.app _ k)) (𝟙 Δ[1]) ≫ η))) ?_ (hηi _)
      rw [hΘU, ← Category.assoc (lift _ _), lift_whiskerRight, const_comp]⟩
  have heU : e ≫ U = U ≫ P₀ ≫ G := by
    rw [Category.assoc, hΘU, ι₁_comp_assoc, hη₁]
  -- the inverse
  obtain ⟨g, hgU, hga⟩ := hPa.exists_lift hU hUall (W ≫ G) (e.app _ a) (by
    refine (congrArg (fun φ : A ⟶ A₀ => φ.app _ a) heU).trans ?_
    exact (congrArg (fun φ : A ⟶ B₀ => G.app _ (φ.app _ a)) hP).symm)
  have h₁ : AreNaturallyEquivalent (P ≫ g) (𝟙 A) :=
    (ha.areNaturallyEquivalent_of_lifts hU hUall
      (by rw [Category.assoc, hgU, ← Category.assoc, hP, Category.assoc, heU]) hga
      ).trans_of_quasicategory he.symm_of_quasicategory
  -- the composite in the other order is equivalent to a map over the base
  obtain ⟨ε, hε₀, hε₁, hεi⟩ := hε
  obtain ⟨Φ, hΦW, hΦ₀, -⟩ := hW.exists_coCartesian_homotopy (g ≫ P) (W ▷ Δ[1] ≫ ε)
    (by rw [ι₀_comp_assoc, hε₀, Category.assoc, hP, ← Category.assoc g, hgU, Category.assoc])
  let f : B ⟶ B := ι₁ ≫ Φ
  have hf : AreNaturallyEquivalent (g ≫ P) f :=
    ⟨Φ, hΦ₀, rfl, isInvertibleTransformation_of_coCartesian hWall fun k => by
      refine isInvertibleEdge_of_edge_eq
        (f := Edge.mk' (SSet.yonedaEquiv (lift (const (W.app _ k)) (𝟙 Δ[1]) ≫ ε))) ?_ (hεi _)
      rw [hΦW, ← Category.assoc (lift _ _), lift_whiskerRight, const_comp]⟩
  have hfW : f ≫ W = W := by
    rw [Category.assoc, hΦW, ι₁_comp_assoc, hε₁, Category.comp_id]
  let b : B _⦋0⦌ := P.app _ a
  have hfb : IsStronglyInitial (f.app _ b) := by
    refine IsStronglyInitial.of_areNaturallyEquivalent hf ?_
    have : IsStronglyInitial ((𝟙 A ≫ P).app _ a) := hPa
    change IsStronglyInitial (P.app _ (g.app _ (P.app _ a)))
    rw [hga]
    exact IsStronglyInitial.of_areNaturallyEquivalent (b := a) (he.comp_right P) this
  -- a map over the base with strongly initial value has a left inverse
  obtain ⟨k, hkW, hkb⟩ := hfb.exists_lift hW hWall W b
    (congrArg (fun φ : B ⟶ B₀ => φ.app _ b) hfW).symm
  have hkf : AreNaturallyEquivalent (k ≫ f) (𝟙 B) := hfb.areNaturallyEquivalent_of_lifts hW hWall
    (by rw [Category.assoc, hfW, hkW, Category.id_comp]) (congrArg (fun y => f.app _ y) hkb)
  have h₂ : AreNaturallyEquivalent (g ≫ P) (𝟙 B) := by
    have h₃ : AreNaturallyEquivalent ((k ≫ g) ≫ P) (𝟙 B) := by
      rw [Category.assoc]
      exact (hf.comp_left k).trans_of_quasicategory hkf
    have h₄ : AreNaturallyEquivalent (k ≫ g) g := by
      have l₁ := (h₁.comp_left (k ≫ g)).symm_of_quasicategory
      have l₂ := h₃.comp_right g
      rw [Category.comp_id] at l₁
      rw [Category.id_comp, Category.assoc (k ≫ g)] at l₂
      exact l₁.trans_of_quasicategory l₂
    exact ((h₄.symm_of_quasicategory).comp_right P).trans_of_quasicategory h₃
  exact ⟨inferInstance, inferInstance, g, h₁.symm_of_quasicategory, h₂⟩

end InfinityCat
