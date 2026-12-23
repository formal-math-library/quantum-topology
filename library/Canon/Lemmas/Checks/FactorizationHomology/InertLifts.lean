/-
Inert lifts of families of objects over singular manifolds.
-/
import Canon.InfinityCat.InfinityOperad
import Canon.Lemmas.Checks.FactorizationHomology.InertThreads
import Canon.Lemmas.Checks.FactorizationHomology.MemberFillers
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.StratifiedFactorization.FamilyVertices
import Canon.Lemmas.StratifiedFactorization.MfldSymmetricMonoidal

/-!
# Inert lifts of families of objects

Let `f : E ⟶ snglrNerve` be an inner fibration.  An inert map of pointed finite sets forgets some
members of a family of objects of `E` and numbers the others anew.  The edge that keeps those by
identities is coCartesian over pointed finite sets.

## Main results

* `BManifold.isCoCartesianEdge_toBase_of_inert`: inert edges of families whose lifts are
  coCartesian.
* `BManifold.exists_inert_lift`: inert maps have coCartesian lifts to families of objects.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
  SimplicialCategory SSet Topology InfinityCat Topology.SnglrFam

noncomputable section

namespace BManifold

variable {E : SSet.{1}} {f : E ⟶ snglrNerve}

/-- Each member of the target of the edge is met by exactly one member of its source. -/
def IsInertFamily (s : snglrTensorNerve _⦋1⦌) : Prop :=
  ∀ l, ∃! j, indexMap s (a := ⟨0⟩) (b := ⟨1⟩) (Fin.zero_le _) j = some l

/-- A map out of a simplex sends the simplices of it to restrictions of one simplex. -/
theorem app_eq_map_yonedaEquiv {X : SSet.{1}} {n : ℕ} (τ : Δ[n] ⟶ X) {d : SimplexCategoryᵒᵖ}
    (u : (Δ[n] : SSet.{1}).obj d) :
    τ.app d u = X.map (stdSimplex.objEquiv u).op (SSet.yonedaEquiv τ) :=
  (congrArg (fun φ : Δ[n] ⟶ X => φ.app d u) (SSet.yonedaEquiv.symm_apply_apply τ)).symm

/-- Markings of a simplex of families are maps from it to the marked families. -/
theorem yonedaEquiv_symm_forget {n : ℕ} {τ : Δ[n] ⟶ snglrTensorNerve}
    (T : {T : snglrMarkedNerve _⦋n⦌ // snglrMarkedNerve.forget.app _ T = SSet.yonedaEquiv τ}) :
    SSet.yonedaEquiv.symm T.1 ≫ snglrMarkedNerve.forget = τ := by
  refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
  rw [Equiv.apply_symm_apply]
  exact T.2

/-- A marked member outside the horn at the first vertex lies on one marking only, if the first edge
is inert. -/
theorem existsUnique_marking_of_inert {n : ℕ} {τ : Δ[n + 1] ⟶ snglrTensorNerve}
    (ht : ∀ l, ∃! j, indexMap (SSet.yonedaEquiv τ) (a := ⟨0⟩) (b := ⟨1⟩) (Fin.zero_le _) j = some l)
    {d : SimplexCategoryᵒᵖ} (w : (markedOver snglrMarkedNerve.forget τ : SSet.{1}).obj d)
    (hw : w.1.1 ∉ (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{1}).Subcomplex).obj d) :
    ∃! T : {T : snglrMarkedNerve _⦋n + 1⦌ //
        snglrMarkedNerve.forget.app _ T = SSet.yonedaEquiv τ},
      (SSet.yonedaEquiv.symm T.1 : Δ[n + 1] ⟶ _).app d w.1.1 = w.1.2 := by
  let θ := (stdSimplex.objEquiv w.1.1).op
  have hhit : ∀ l, l ≠ 0 → ∃ v, θ.unop.toOrderHom v = l := fun l hl => by
    by_contra hne
    obtain ⟨⟨d⟩⟩ := d
    exact hw ((mem_horn_iff_notMem_range _ 0).2 ⟨l, hl, hne⟩)
  obtain ⟨T, ⟨hT, hT'⟩, hu⟩ := existsUnique_thread_of_inert ht θ hhit w.1.2 (by
    exact w.2.trans (app_eq_map_yonedaEquiv τ w.1.1))
  exact ⟨⟨T, hT⟩, hT', fun T' hT'' => Subtype.ext (hu T'.1 ⟨T'.2, hT''⟩)⟩

/-- An inert edge of families is coCartesian over families of singular manifolds when its lifts are
coCartesian. -/
theorem isCoCartesianEdge_toBase_of_inert
    (e : (alongMembers snglrMarkedNerve.forget snglrMarkedNerve.member f) _⦋1⦌)
    (he : IsInertFamily e.base)
    (hlift : ∀ (S : snglrMarkedNerve _⦋1⦌)
      (h : snglrMarkedNerve.forget.app _ S = snglrTensorNerve.map (𝟙 _) e.base),
      IsCoCartesianEdge f (e.lift (𝟙 _) S h)) :
    IsCoCartesianEdge (alongMembers.toBase snglrMarkedNerve.forget snglrMarkedNerve.member f)
      e := by
  intro n σ₀ τ hσ₀ he₀
  let t : snglrTensorNerve _⦋n + 2⦌ := SSet.yonedaEquiv τ
  let θ₁ : op ⦋n + 2⦌ ⟶ op ⦋1⦌ := (stdSimplex.objEquiv (hornInitialEdge.{1} n).1).op
  have hb : e.base = snglrTensorNerve.map θ₁ t := by
    refine (congrArg Members.base he₀.symm).trans ?_
    exact (ConcreteCategory.congr_hom (congr_app hσ₀ _) (hornInitialEdge n)).trans
      (app_eq_map_yonedaEquiv τ _)
  have ht : ∀ l, ∃! j, indexMap t (a := ⟨0⟩) (b := ⟨1⟩) (Fin.zero_le _) j = some l := by
    have key : ∀ s, e.base = s → IsInertFamily s := by
      rintro _ rfl
      exact he
    have h := key _ hb
    let w := CoherentNerve.Chains.edge (J := ULift.{0} (Fin 2)) ⟨0⟩ ⟨1⟩ (Fin.zero_le _) (op ⦋0⦌)
    have h' : indexMap (snglrTensorNerve.map θ₁ t) (a := ⟨0⟩) (b := ⟨1⟩) (Fin.zero_le _) =
        indexMap t (a := ⟨0⟩) (b := ⟨1⟩) (Fin.zero_le _) :=
      (index_eq_indexMap (σ := snglrTensorNerve.map θ₁ t) (a := ⟨0⟩) (b := ⟨1⟩)
        (Fin.zero_le _) _ w).symm.trans (index_eq_indexMap (σ := t) (a := ⟨0⟩) (b := ⟨1⟩)
          (Fin.zero_le _) _ (CoherentNerve.Chains.push θ₁.unop.toOrderHom.uliftMap w))
    exact fun l => h' ▸ h l
  have hfill : ∀ T : {T : snglrMarkedNerve _⦋n + 2⦌ // snglrMarkedNerve.forget.app _ T = t},
      ∃ G : Δ[n + 2] ⟶ E, Λ[n + 2, 0].ι ≫ G =
        memberAlong σ₀ (Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm T.1)
          (by rw [Category.assoc, yonedaEquiv_symm_forget T, hσ₀]) ∧
        G ≫ f = SSet.yonedaEquiv.symm T.1 ≫ snglrMarkedNerve.member := fun T => by
    have hS : snglrMarkedNerve.forget.app _ (snglrMarkedNerve.map θ₁ T.1) =
        snglrTensorNerve.map (𝟙 _) e.base :=
      (NatTrans.naturality_apply snglrMarkedNerve.forget _ _).trans
        ((congrArg _ T.2).trans (hb.symm.trans e.map_id_base.symm))
    refine hlift _ hS n _ _ (memberAlong_comp _ _ _) ?_
    exact lift_eq_of_eq he₀ rfl _ _
  choose G hG₀ hG using hfill
  obtain ⟨x, hx, hx₀, -⟩ := exists_extension_of_fillers yonedaEquiv_symm_forget
    (fun w hw => existsUnique_marking_of_inert ht w hw) σ₀ hσ₀ G hG hG₀
  exact ⟨x, hx₀, hx⟩

/-! ### Inert lifts -/

section Keep

variable (X : SnglrFam) {l : ℕ} {α : Fin X.card → Option (Fin l)} {s : Fin l → Fin X.card}

/-- The members of a family that an inert map keeps. -/
def keptFamily (s : Fin l → Fin X.card) : SnglrFam :=
  ⟨l, fun j => X.mem (s j)⟩

variable {X} (hs : ∀ i j, α i = some j ↔ i = s j)

/-- The morphism to the members that an inert map keeps, by the identities. -/
def keepHom : X ⟶ keptFamily X s :=
  ⟨⟨α, fun i j h => idMap X (op ⦋0⦌) i (s j) (congrArg some ((hs i j).1 h))⟩,
    fun i i' j h h' hne => absurd (((hs i j).1 h).trans ((hs i' j).1 h').symm) hne⟩

/-- Every point of a kept member is the image of itself. -/
theorem isExhaustive_keepHom : IsExhaustive (keepHom hs) := fun q =>
  ⟨⟨s q.1, q.2⟩, (hs _ _).2 rfl, rfl⟩

/-- The morphism to the kept members, with a marked member. -/
def keepPtHom (j : Fin l) : @Quiver.Hom SnglrFamPt _ ⟨X, s j⟩ ⟨keptFamily X s, j⟩ :=
  ⟨keepHom hs, (hs (s j) j).2 rfl⟩

/-- The edge of the kept members, with a marked member. -/
def keptMark (j : Fin l) : snglrMarkedNerve _⦋1⦌ :=
  (CoherentNerve.ofNerve SnglrFamPt).app (op ⦋1⦌) (ComposableArrows.mk₁ (keepPtHom hs j))

/-- The edge to the kept members. -/
def keptEdge : snglrTensorNerve _⦋1⦌ :=
  (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ (keepHom hs))

/-- The edge with a marked member is the edge to the kept members. -/
theorem forget_keptMark (j : Fin l) :
    snglrMarkedNerve.forget.app _ (keptMark hs j) = keptEdge hs := by
  refine (forget_ofNerve _).trans (congrArg _ (ComposableArrows.ext₁ rfl rfl ?_))
  refine Eq.trans ?_ ((Category.id_comp (keepHom hs ≫ 𝟙 _)).trans (Category.comp_id _)).symm
  exact (CoherentNerve.underlying_map SnglrFamPt.forget _).trans
    ((homEquiv' _ _).symm_apply_eq.2 rfl)

/-- A kept member is kept by its identity. -/
theorem member_keptMark (j : Fin l) :
    snglrMarkedNerve.member.app _ (keptMark hs j) =
      snglrNerve.σ 0 (snglrNerve.vertex (X.mem (s j))) := by
  rw [← Topology.snglrNerve.ofNerve_mk₀]
  refine (member_ofNerve _).trans ?_
  refine Eq.trans (congrArg _ ?_) (SSet.σ_naturality_apply (CoherentNerve.ofNerve SnglrInfty)
    (n := 0) 0 _)
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

end Keep

section Lift

variable {X : SnglrFam} {l : ℕ} {α : Fin X.card → Option (Fin l)} {s : Fin l → Fin X.card}
  (hs : ∀ i j, α i = some j ↔ i = s j)

/-- The index map of the edge to the kept members is the given one. -/
theorem indexMap_keptEdge :
    indexMap (keptEdge hs) (a := ⟨0⟩) (b := ⟨1⟩) (Fin.zero_le _) = α :=
  indexMap_ofNerve (keepHom hs)

/-- The edge to the kept members is inert. -/
theorem isInertFamily_keptEdge : IsInertFamily (keptEdge hs) := fun j =>
  ⟨s j, (congrFun (indexMap_keptEdge hs) (s j)).trans ((hs _ _).2 rfl), fun i hi =>
    (hs i j).1 ((congrFun (indexMap_keptEdge hs) i).symm.trans hi)⟩

/-- The markings of the edge to the kept members are those by the kept members. -/
theorem exists_eq_keptMark (T : snglrMarkedNerve _⦋1⦌)
    (hT : snglrMarkedNerve.forget.app _ T = keptEdge hs) : ∃ j, keptMark hs j = T := by
  obtain ⟨o, ho, rfl⟩ := exists_eq_markThread T hT
  have h : α (o ⟨0⟩) = some (o ⟨1⟩) :=
    (congrFun (indexMap_keptEdge hs) _).symm.trans (ho (a := ⟨0⟩) (b := ⟨1⟩) (Fin.zero_le _))
  refine ⟨o ⟨1⟩, marked_ext (fun v => ?_) ((forget_keptMark hs _).trans hT.symm)⟩
  obtain ⟨⟨v⟩⟩ := v
  have hv : ∀ v : Fin 2, v = 0 ∨ v = 1 := by decide
  rcases hv v with rfl | rfl
  · exact congrArg (Sigma.mk X) ((hs _ _).1 h).symm
  · rfl

end Lift

/-- Maps out of the horn `Λ[1, 0]` agree when they agree at the vertex. -/
theorem hornZero_ext {Y : SSet.{1}} {a b : (Λ[1, 0] : SSet.{1}) ⟶ Y}
    (h : a.app _ hornZeroVertex = b.app _ hornZeroVertex) : a = b := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun u => ?_
  rw [horn_one_zero_eq u]
  exact (NatTrans.naturality_apply a _ _).trans
    ((congrArg _ h).trans (NatTrans.naturality_apply b _ _).symm)

/-- The edge of a constant map is degenerate. -/
theorem yonedaEquiv_const_one {Y : SSet.{1}} (y : Y _⦋0⦌) :
    SSet.yonedaEquiv (SSet.const y : Δ[1] ⟶ Y) = Y.σ 0 y :=
  congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => Y.map θ.op y) (SimplexCategory.isTerminalZero.hom_ext _ _)

variable (f) in
/-- Inert maps have coCartesian lifts to families of objects, whose members are some of the given
ones. -/
theorem exists_inert_lift [InnerFibration f] [Quasicategory snglrNerve]
    [∀ X Y : SnglrFam, KanComplex (sHom X Y)]
    (x : (alongMembers snglrMarkedNerve.forget snglrMarkedNerve.member f) _⦋0⦌)
    (g : NFin.{1} _⦋1⦌) (hg : NFin.IsInertEdge g) (h : NFin.δ 1 g = (familyProj f).app _ x) :
    ∃ e : (alongMembers snglrMarkedNerve.forget snglrMarkedNerve.member f) _⦋1⦌,
      (alongMembers snglrMarkedNerve.forget snglrMarkedNerve.member f).δ 1 e = x ∧
        (familyProj f).app _ e = g ∧ IsCoCartesianEdge (familyProj f) e ∧
          IsCoCartesianEdge snglrTensorNerve.proj (Members.base e) ∧
            ∀ m h, ∃ m' h', Members.lift ((alongMembers snglrMarkedNerve.forget
              snglrMarkedNerve.member f).δ 0 e) (𝟙 _) m h = x.lift (𝟙 _) m' h' := by
  obtain ⟨X, hX⟩ := exists_eq_famVertex x.base
  have hg' : NFin.δ 1 g = NFin.pt X.card :=
    h.trans ((congrArg (snglrTensorNerve.proj.app _) hX).trans (ComposableArrows.ext₀ rfl))
  obtain ⟨l, α, rfl⟩ := NFin.exists_mk₁_of_δ_one g hg'
  choose s hs hsu using hg
  have hs' : ∀ i j, α i = some j ↔ i = s j := fun i j => ⟨hsu j i, by rintro rfl; exact hs j⟩
  let τ : Δ[1] ⟶ snglrTensorNerve := SSet.yonedaEquiv.symm (keptEdge hs')
  have hτ : SSet.yonedaEquiv τ = keptEdge hs' := SSet.yonedaEquiv.apply_symm_apply _
  have hv : ∀ T : {T : snglrMarkedNerve _⦋1⦌ //
      snglrMarkedNerve.forget.app _ T = SSet.yonedaEquiv τ}, ∃ j, keptMark hs' j = T.1 :=
    fun T => exists_eq_keptMark hs' T.1 (T.2.trans hτ)
  choose j hj using hv
  have hfor : ∀ i, snglrMarkedNerve.forget.app _ (ptVertex X i) =
      snglrTensorNerve.map (𝟙 _) x.base :=
    fun i => (forget_ptVertex X i).trans (hX.symm.trans x.map_id_base.symm)
  have hx₀ : (SSet.const x : (Λ[1, 0] : SSet.{1}) ⟶ _) ≫ alongMembers.toBase _ _ f =
      Λ[1, 0].ι ≫ τ := by
    refine hornZero_ext ((congrArg Members.base (SSet.const_app_vertex x hornZeroVertex)).trans ?_)
    exact hX.trans (eq_ofNerve_mk₀ (τ.app _ hornZeroVertex.1)).symm
  have hG : ∀ T : {T : snglrMarkedNerve _⦋1⦌ //
      snglrMarkedNerve.forget.app _ T = SSet.yonedaEquiv τ},
      (SSet.const (x.lift (𝟙 _) _ (hfor (s (j T)))) : Δ[1] ⟶ E) ≫ f =
        SSet.yonedaEquiv.symm T.1 ≫ snglrMarkedNerve.member := fun T => by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.const_comp]
    refine (yonedaEquiv_const_one _).trans (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm)
    rw [Equiv.apply_symm_apply]
    exact (congrArg _ ((x.over _ _ _).trans (member_ptVertex X _))).trans
      ((member_keptMark hs' (j T)).symm.trans (congrArg _ (hj T)))
  have hG₀ : ∀ T : {T : snglrMarkedNerve _⦋1⦌ //
      snglrMarkedNerve.forget.app _ T = SSet.yonedaEquiv τ},
      Λ[1, 0].ι ≫ (SSet.const (x.lift (𝟙 _) _ (hfor (s (j T)))) : Δ[1] ⟶ E) =
        memberAlong (SSet.const x) (Λ[1, 0].ι ≫ SSet.yonedaEquiv.symm T.1)
          (by rw [Category.assoc, yonedaEquiv_symm_forget T, hx₀]) := fun T => by
    have hm : ptVertex X (s (j T)) =
        (SSet.yonedaEquiv.symm T.1 : Δ[1] ⟶ snglrMarkedNerve).app _ hornZeroVertex.1 := by
      rw [← hj T]
      exact (eq_ofNerve_mk₀ ((SSet.yonedaEquiv.symm (keptMark hs' (j T)) : Δ[1] ⟶ _).app _
        hornZeroVertex.1)).symm
    refine hornZero_ext ((SSet.const_app_vertex _ hornZeroVertex.1).trans ?_)
    have hx := SSet.const_app_vertex x hornZeroVertex
    exact lift_eq_of_eq hx.symm hm (hfor _) ((congrArg _ hm.symm).trans ((hfor _).trans
      (congrArg (fun y => snglrTensorNerve.map (𝟙 _) (Members.base y)) hx.symm)))
  obtain ⟨e, he, he₀, hT⟩ := exists_extension_of_fillers yonedaEquiv_symm_forget
    (fun w hw => existsUnique_marking_of_inert (hτ ▸ isInertFamily_keptEdge hs') w hw)
    (SSet.const x) hx₀ _ hG hG₀
  have hb : Members.base (SSet.yonedaEquiv e) = keptEdge hs' :=
    (SSet.yonedaEquiv_comp e _).symm.trans ((congrArg _ he).trans hτ)
  have hlift : ∀ (S : snglrMarkedNerve _⦋1⦌) (h : snglrMarkedNerve.forget.app _ S =
      snglrTensorNerve.map (𝟙 _) (Members.base (SSet.yonedaEquiv e))), ∃ m hm,
      Members.lift (SSet.yonedaEquiv e) (𝟙 _) S h = E.σ 0 (x.lift (𝟙 _) m hm) := fun S hS => by
    let T : {T : snglrMarkedNerve _⦋1⦌ // snglrMarkedNerve.forget.app _ T = SSet.yonedaEquiv τ} :=
      ⟨S, hS.trans ((Members.map_id_base _).trans (hb.trans hτ.symm))⟩
    have hS' : SSet.yonedaEquiv (SSet.yonedaEquiv.symm S) = S := SSet.yonedaEquiv.apply_symm_apply S
    exact ⟨_, hfor (s (j T)), (lift_eq_of_eq rfl hS'.symm hS ((congrArg _ hS').trans hS)).trans
      ((congrArg SSet.yonedaEquiv (hT T)).trans (yonedaEquiv_const_one _))⟩
  have hc : IsCoCartesianEdge snglrTensorNerve.proj (Members.base (SSet.yonedaEquiv e)) := by
    have h : IsExhaustive (edgeHom (keptEdge hs')) :=
      (edgeHom_ofNerve (keepHom hs')) ▸ isExhaustive_keepHom hs'
    exact hb ▸ h.isCoCartesianEdge
  refine ⟨SSet.yonedaEquiv e, ?_, ?_, (isCoCartesianEdge_toBase_of_inert _
    (hb ▸ isInertFamily_keptEdge hs') fun S hS => ?_).comp_of_app hc, hc, fun m hm => ?_⟩
  · refine (NatTrans.naturality_apply e (SimplexCategory.δ (1 : Fin 2)).op _).symm.trans ?_
    refine Eq.trans ?_ ((ConcreteCategory.congr_hom (congr_app he₀ _) hornZeroVertex).trans
      (SSet.const_app_vertex x hornZeroVertex))
    exact congrArg (e.app _) (SSet.stdSimplex.obj₀Equiv.injective rfl)
  · exact (congrArg (snglrTensorNerve.proj.app _) hb).trans
      (CoherentNerve.toNerveApp_ofNerve_mk₁ _ (keepHom hs'))
  · obtain ⟨m, hm, h'⟩ := hlift S hS
    exact h' ▸ isCoCartesianEdge_σ inferInstance _
  · have hX' : snglrTensorNerve.δ 0 (Members.base (SSet.yonedaEquiv e)) =
        famVertex (keptFamily X s) := (congrArg _ hb).trans (eq_ofNerve_mk₀ _)
    obtain ⟨i, rfl, -⟩ := existsUnique_ptVertex (keptFamily X s) (𝟙 _) m
      (hm.trans (congrArg (snglrTensorNerve.map (𝟙 _)) hX'))
    have hS := (forget_keptMark hs' i).trans (hb.symm.trans (Members.map_id_base _).symm)
    obtain ⟨m', hm', h'⟩ := hlift (keptMark hs' i) hS
    refine ⟨m', hm', ?_⟩
    have hi : snglrMarkedNerve.map (𝟙 _) (ptVertex (keptFamily X s) i) =
        snglrMarkedNerve.δ 0 (keptMark hs' i) := (Functor.map_id_apply snglrMarkedNerve _ _).trans
      (eq_ofNerve_mk₀ (snglrMarkedNerve.δ 0 (keptMark hs' i))).symm
    have hn := Members.natural (SSet.yonedaEquiv e) (𝟙 _) (SimplexCategory.δ (0 : Fin 2)).op
      (keptMark hs' i) hS ((NatTrans.naturality_apply snglrMarkedNerve.forget _ _).trans
        ((congrArg _ hS).trans (Functor.map_comp_apply snglrTensorNerve _ _ _).symm))
    rw [h'] at hn
    refine Eq.trans ?_ (hn.trans (δ_comp_σ_self_apply (i := (0 : Fin 1)) _))
    have hk : (SimplexCategory.δ (0 : Fin 2)).op ≫ 𝟙 _ = 𝟙 _ ≫ (SimplexCategory.δ (0 : Fin 2)).op :=
      (Category.comp_id _).trans (Category.id_comp _).symm
    exact (Members.lift_congr (SSet.yonedaEquiv e) hk _ _ (hm.trans
      ((Functor.map_comp_apply snglrTensorNerve _ _ _).symm.trans (congrArg (fun θ =>
        snglrTensorNerve.map θ (Members.base (SSet.yonedaEquiv e))) hk)))).trans
          (lift_eq_of_eq rfl hi _ _)

end BManifold
