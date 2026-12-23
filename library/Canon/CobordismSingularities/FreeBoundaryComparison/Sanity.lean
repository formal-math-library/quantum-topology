import Canon.CobordismSingularities.FreeBoundaryComparison
import Canon.CobordismSingularities.FreeBoundaryInclusion.Sanity
import Canon.CobordismSingularities.LinkEvaluation
import Canon.Lemmas.CobordismSingularities.Test.Cone
import Canon.Lemmas.CobordismSingularities.Test.ExtraCircle
import Canon.Lemmas.CobordismSingularities.Test.PointLink

/-!
# Tests for the comparison of cones on points with the half-interval

* A map is the span with the identity as first leg: it sends the cone to the half-interval if
  and only if the image of the cone is in the component of the half-interval.
* Only the component of the image of the cone matters.
* A map with values among the empty bordisms does not send a cone to the half-interval, whatever
  map it follows.
* No map sends the cone on the empty link to the half-interval: that cone ends at nothing.
* Strict functors on the two targets that agree on the apex give the cone and the half-interval
  values in one component: the boundary condition of a theory is read off at either.
* A map that sends the cone to the half-interval also does so after a map that fixes the
  component of the half-interval, sends each end of the cone into the component of that end of
  the half-interval, has a target that is not empty, and can only exist for a nonempty link.
* The link at the end of the half-interval carries the times, vectors and frame of that end.
* For this link the map that forgets the singular stratum sends the cone to the half-interval.
* A span with nothing in its apex, or whose first leg forgets all manifolds, does not send the
  cone to the half-interval; a span through which one that does factors, does.
* In dimension one that map takes the cone to another 1-morphism than the half-interval, of the
  same component: paths are needed.
* In a span of two copies, one over the cone and another over the half-interval do not make up
  for one over both.
* In dimension one, with a circle added for every singular point, that map still has the right
  target but does not send the cone to the half-interval: the whole 1-morphism counts.
-/

namespace CobordismSingularities.FreeBoundaryComparisonSanity

open CategoryTheory Simplicial Opposite HigherCat CobordismProgram
open FreeBoundaryInclusionSanity

variable {n : ℕ} {Y : Link (n + 1) 0} {f g : Y.datum.bord ⟶ freeBoundaryBord n}

/-- The image of the cone under a map. -/
noncomputable abbrev coneImage (f : Y.datum.bord ⟶ freeBoundaryBord n) :
    (((freeBoundaryBord n).obj (1 : ℕ)).obj (op (morphismIndex (n + 1) 1))) _⦋0⦌ :=
  ((f.app (1 : ℕ)).app (op (morphismIndex (n + 1) 1))).app (op ⦋0⦌)
    (Y.datum.cone Y.singularLabel)

/-- A map sends the cone to the half-interval, as the span with the identity as first leg, if and
only if the image of the cone lies in the component of the half-interval. -/
theorem sendsConeToHalfInterval_id_iff :
    SendsConeToHalfInterval Y (𝟙 Y.datum.bord) f ↔
      SSet.π₀.mk (coneImage f) = SSet.π₀.mk (halfIntervalCell n) :=
  ⟨fun ⟨_, hw, hg⟩ => (congrArg
      (SSet.mapπ₀ ((f.app (1 : ℕ)).app (op (morphismIndex (n + 1) 1)))) hw :).symm.trans hg,
    fun h => ⟨Y.datum.cone Y.singularLabel, rfl, h⟩⟩

/-- A span that sends the cone to the half-interval after a map into its apex already does so
before it. -/
theorem of_comp {W W' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)} (e : W' ⟶ W)
    {a : W ⟶ Y.datum.bord} {b : W ⟶ freeBoundaryBord n}
    (h : SendsConeToHalfInterval Y (e ≫ a) (e ≫ b)) : SendsConeToHalfInterval Y a b :=
  have ⟨w, hw, hg⟩ := h
  ⟨((e.app (1 : ℕ)).app (op (morphismIndex (n + 1) 1))).app (op ⦋0⦌) w, hw, hg⟩

/-- **Non-example.** A span with no 1-morphisms in its apex does not send the cone to the
half-interval. -/
theorem not_of_isEmpty {W : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
    [IsEmpty (((W.obj (1 : ℕ)).obj (op (morphismIndex (n + 1) 1))) _⦋0⦌)]
    (a : W ⟶ Y.datum.bord) (b : W ⟶ freeBoundaryBord n) : ¬ SendsConeToHalfInterval Y a b :=
  fun h => have ⟨w, _⟩ := h
  isEmptyElim w

/-- A map that takes the cone to the half-interval sends it there. -/
theorem of_eq (h : coneImage f = halfIntervalCell n) : SendsConeToHalfInterval Y (𝟙 _) f :=
  sendsConeToHalfInterval_id_iff.2 (congrArg SSet.π₀.mk h)

/-- A path from the image of the cone to the half-interval suffices. -/
theorem of_edge (e : SSet.Edge (coneImage f) (halfIntervalCell n)) :
    SendsConeToHalfInterval Y (𝟙 _) f :=
  sendsConeToHalfInterval_id_iff.2 (SSet.π₀.sound e)

/-- Only the component of the image of the cone matters. -/
theorem congr_of_edge (hf : SendsConeToHalfInterval Y (𝟙 _) f)
    (e : SSet.Edge (coneImage f) (coneImage g)) : SendsConeToHalfInterval Y (𝟙 _) g :=
  sendsConeToHalfInterval_id_iff.2
    ((SSet.π₀.sound e).symm.trans (sendsConeToHalfInterval_id_iff.1 hf))

/-- Following with a map that fixes the component of the half-interval changes nothing. -/
theorem comp_of_fixes {W : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)} {a : W ⟶ Y.datum.bord}
    {b : W ⟶ freeBoundaryBord n} (hf : SendsConeToHalfInterval Y a b)
    (h : freeBoundaryBord n ⟶ freeBoundaryBord n)
    (hh : SSet.π₀.mk (((h.app (1 : ℕ)).app (op (morphismIndex (n + 1) 1))).app (op ⦋0⦌)
      (halfIntervalCell n)) = SSet.π₀.mk (halfIntervalCell n)) :
    SendsConeToHalfInterval Y a (b ≫ h) :=
  have ⟨w, hw, hg⟩ := hf
  ⟨w, hw, (congrArg (SSet.mapπ₀ ((h.app (1 : ℕ)).app (op (morphismIndex (n + 1) 1)))) hg :).trans
    hh⟩

/-- **The boundary condition is read off at either 1-morphism.**  For a span that sends the cone
to the half-interval, maps `Z'` and `Z` out of the two targets into one `Γ`-object that agree on
the apex have their values at the cone and at the half-interval in one component. -/
theorem values_agree {W C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)} {a : W ⟶ Y.datum.bord}
    {b : W ⟶ freeBoundaryBord n} (h : SendsConeToHalfInterval Y a b) (Z' : Y.datum.bord ⟶ C)
    (Z : freeBoundaryBord n ⟶ C) (hZ : a ≫ Z' = b ≫ Z) :
    SSet.π₀.mk (((Z'.app (1 : ℕ)).app (op (morphismIndex (n + 1) 1))).app (op ⦋0⦌)
        (Y.datum.cone Y.singularLabel)) =
      SSet.π₀.mk (((Z.app (1 : ℕ)).app (op (morphismIndex (n + 1) 1))).app (op ⦋0⦌)
        (halfIntervalCell n)) := by
  obtain ⟨w, hw, hg⟩ := h
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (NatTrans.congr_app hZ (1 : ℕ)) (op (morphismIndex (n + 1) 1))) (op ⦋0⦌)) w
  exact ((congrArg (SSet.mapπ₀ ((Z'.app (1 : ℕ)).app (op (morphismIndex (n + 1) 1)))) hw :).symm.trans
    (congrArg SSet.π₀.mk he :)).trans
      (congrArg (SSet.mapπ₀ ((Z.app (1 : ℕ)).app (op (morphismIndex (n + 1) 1)))) hg :)

/-- Each vertex of the image of the cone lies in the component of that vertex of the
half-interval: source goes to source and target to target. -/
theorem vertex (hf : SendsConeToHalfInterval Y (𝟙 _) f)
    (v : zeroIndex (n + 1) ⟶ morphismIndex (n + 1) 1) :
    SSet.π₀.mk ((((freeBoundaryBord n).obj (1 : ℕ)).map v.op).app (op ⦋0⦌) (coneImage f)) =
      SSet.π₀.mk ((((freeBoundaryBord n).obj (1 : ℕ)).map v.op).app (op ⦋0⦌)
        (halfIntervalCell n)) :=
  congrArg (SSet.mapπ₀ (((freeBoundaryBord n).obj (1 : ℕ)).map v.op))
    (sendsConeToHalfInterval_id_iff.1 hf)

/-- The image of the cone does not end at nothing. -/
theorem not_targetEmpty (hf : SendsConeToHalfInterval Y (𝟙 _) f) : ¬ TargetEmpty (coneImage f) :=
  fun h => mk_ne_halfIntervalCell h (sendsConeToHalfInterval_id_iff.1 hf)

/-- The map of a `Γ`-object to itself that forgets every manifold: the action of the zero
morphisms of Segal's category. -/
noncomputable def forgetValues (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)) : A ⟶ A where
  app m := A.map (SegalGamma.ofFun (m := m) (m' := m) fun _ => 0)
  naturality m m' f := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg A.map (SegalGamma.hom_ext fun t => ?_)
    have hz : ∀ (a : SegalGamma) (x : Fin (Nat.succ a)),
        (SegalGamma.ofFun (m := a) (m' := a) fun _ => 0).hom.toFun x = 0 := fun a x =>
      Fin.cases rfl (fun _ => rfl) x
    exact (hz m' _).trans (((congrArg f.hom.toFun (hz m t)).trans f.hom.map_point).symm)

/-- The map of the framed bordisms with free boundary to themselves that forgets every manifold. -/
noncomputable abbrev forgetManifolds (n : ℕ) : freeBoundaryBord n ⟶ freeBoundaryBord n :=
  forgetValues (freeBoundaryBord n)

/-- Every 1-morphism has empty target once every manifold is forgotten. -/
theorem targetEmpty_forgetManifolds
    (x : (((freeBoundaryBord n).obj (1 : ℕ)).obj (op (morphismIndex (n + 1) 1))) _⦋0⦌) :
    TargetEmpty ((((forgetManifolds n).app (1 : ℕ)).app _).app (op ⦋0⦌) x) := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro z ⟨hz, -⟩
  obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hz
  obtain ⟨h, -⟩ := Set.mem_iUnion.1 hβ
  exact (Fin.succ_ne_zero _).symm h

/-- **Non-example.** A map with empty values does not send the cone to the half-interval. -/
theorem not_forgetManifolds (f : Y.datum.bord ⟶ freeBoundaryBord n) :
    ¬ SendsConeToHalfInterval Y (𝟙 _) (f ≫ forgetManifolds n) := fun h =>
  mk_ne_halfIntervalCell (targetEmpty_forgetManifolds _) (sendsConeToHalfInterval_id_iff.1 h)

/-- **Non-example.** A span whose first leg forgets every manifold does not send the cone to the
half-interval, whatever its second leg, as soon as some map sends the cone there. -/
theorem not_forget_first_leg (hf : SendsConeToHalfInterval Y (𝟙 _) f)
    (g : Y.datum.bord ⟶ freeBoundaryBord n) :
    ¬ SendsConeToHalfInterval Y (forgetValues Y.datum.bord) g := by
  rintro ⟨w, hw, -⟩
  have e : forgetValues Y.datum.bord ≫ f = f ≫ forgetManifolds n :=
    NatTrans.ext (funext fun m => f.naturality _)
  refine mk_ne_halfIntervalCell (targetEmpty_forgetManifolds
    (((f.app (1 : ℕ)).app (op (morphismIndex (n + 1) 1))).app (op ⦋0⦌) w)) ?_
  have h := (congrArg (SSet.mapπ₀ ((f.app (1 : ℕ)).app (op (morphismIndex (n + 1) 1)))) hw :).trans
    (sendsConeToHalfInterval_id_iff.1 hf)
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (NatTrans.congr_app e (1 : ℕ)) (op (morphismIndex (n + 1) 1))) (op ⦋0⦌)) w
  exact (congrArg SSet.π₀.mk he :).symm.trans (show _ = _ from h)

/-- The half-interval is not sent to the empty component either: forgetting every manifold moves
it out of its component. -/
theorem mk_forgetManifolds_halfIntervalCell :
    SSet.π₀.mk ((((forgetManifolds n).app (1 : ℕ)).app _).app (op ⦋0⦌) (halfIntervalCell n)) ≠
      SSet.π₀.mk (halfIntervalCell n) := by
  refine mk_ne_halfIntervalCell (Set.eq_empty_of_forall_notMem ?_)
  rintro z ⟨hz, -⟩
  obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hz
  obtain ⟨h, -⟩ := Set.mem_iUnion.1 hβ
  exact (Fin.succ_ne_zero _).symm h

/-- The tuple of no framed bordisms over given intervals. -/
def noBordisms {K : (Fin (n + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (I : ∀ d : Fin (n + 1), HigherBord.IntSimplex (K.unop d).len L.unop.len) :
    (((HigherBord.PBordFrGamma (n + 1) (n + 1)).obj (0 : ℕ)).obj K).obj L :=
  ⟨(I, fun β => β.elim0), ⟨0, fun β => β.elim0⟩, fun β => β.elim0⟩

/-- The map to the empty bordisms: it keeps the intervals alone. -/
noncomputable def emptyMap (Y : Link (n + 1) 0) : Y.datum.bord ⟶ freeBoundaryBord n where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom fun p =>
            (((freeBoundaryBord n).map
              (SegalGamma.ofFun (m' := m) (Fin.elim0 : Fin 0 → _))).app K).app L
              ((((freeBoundaryInclusion n).app (0 : ℕ)).app K).app L (noBordisms p.1.1))
          naturality := fun L L' g => by
            ext p : 3
            refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun b => ?_)))
            ext z
            refine iff_of_false (fun h => ?_) fun h => ?_
            · obtain ⟨β, -⟩ := Set.mem_iUnion.1 h
              exact β.elim0
            · obtain ⟨β, -⟩ := Set.mem_iUnion.1 h
              exact β.elim0 }
      naturality := fun K K' g => by
        ext L p : 4
        refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun b => ?_)))
        ext z
        refine iff_of_false (fun h => ?_) fun h => ?_
        · obtain ⟨β, -⟩ := Set.mem_iUnion.1 h
          exact β.elim0
        · obtain ⟨β, -⟩ := Set.mem_iUnion.1 h.1
          exact β.elim0 }
  naturality m m' g := by
    ext K L p : 6
    refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun b => ?_)))
    ext z
    refine iff_of_false (fun h => ?_) fun h => ?_
    · obtain ⟨β, -⟩ := Set.mem_iUnion.1 h
      exact β.elim0
    · obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 h
      obtain ⟨-, hz⟩ := Set.mem_iUnion.1 hβ
      obtain ⟨β', -⟩ := Set.mem_iUnion.1 hz
      exact β'.elim0

/-- **Non-example.** For every link there is a map that does not send the cone to the
half-interval: the map to the empty bordisms. -/
theorem not_emptyMap (Y : Link (n + 1) 0) :
    ¬ SendsConeToHalfInterval Y (𝟙 _) (emptyMap Y) := by
  rw [sendsConeToHalfInterval_id_iff]
  refine mk_ne_halfIntervalCell (Set.eq_empty_of_forall_notMem ?_)
  rintro z ⟨hz, -⟩
  obtain ⟨β, -⟩ := Set.mem_iUnion.1 hz
  exact β.elim0

/-- The empty link of codimension `1`. -/
noncomputable def emptyLink (n : ℕ) : Link (n + 1) 0 where
  cell := (((HigherBord.PBordFrGamma (n + 1) (n + 1)).map
      (SegalGamma.ofFun (m' := 1) (Fin.elim0 : Fin 0 → _))).app _).app _
    (noBordisms (K := op (morphismIndex (n + 1) 0)) (L := op ⦋0⦌) (linkIntervals (n + 1) 0))
  intervals_eq := rfl
  closed z hz := by
    obtain ⟨β, -⟩ := Set.mem_iUnion.1 hz
    exact β.elim0
  cylinder z hz := by
    obtain ⟨β, -⟩ := Set.mem_iUnion.1 hz
    exact β.elim0

/-- There are links and maps for which the cone is not sent to the half-interval. -/
theorem exists_not_sends (n : ℕ) : ∃ (Y : Link (n + 1) 0) (f : Y.datum.bord ⟶ freeBoundaryBord n),
    ¬ SendsConeToHalfInterval Y (𝟙 _) f :=
  ⟨emptyLink n, emptyMap _, not_emptyMap _⟩

open HigherBord FreeBoundarySanity in
/-- The framed point at the end of the half-interval has the times, the time components of the
vectors and the frame of the target of the half-interval. -/
theorem halfIntervalEnd_mem_targetEnd {z}
    (hz : z ∈ (halfIntervalEnd n).cell.1.2 (0 : Fin 1)) :
    ∃ w ∈ (targetEnd n).1.1.2 (0 : Fin 1),
      w.1.1.2 = z.1.1.2 ∧ w.1.2.2 = z.1.2.2 ∧ w.2 = z.2 := by
  obtain ⟨-, hbox, -, hv⟩ := (StrSimplex.mem_graphInf_box _ _ _ z).1 hz
  have h0 : 3 / 4 < z.1.1.2.1 0 ∧ z.1.1.2.1 0 < 1 := by
    have h := hbox 0
    simpa [linkIntervals, upperInterval] using h
  have h1 : ∀ i : Fin (n + 1), 0 < z.1.1.2.1 i ∧ z.1.1.2.1 i < 1 := by
    intro i
    rcases eq_or_ne i 0 with rfl | hi
    · exact ⟨by linarith [h0.1], h0.2⟩
    · have h := hbox i
      simpa [linkIntervals, Fin.val_ne_zero_iff.2 hi, IntSimplex.unitFamily] using h
  let y : Total 1 (n + 1) 0 := (fun _ => z.1.1.2.1 0 - 1 / 2, z.1.1.2)
  refine ⟨_, targetEnd_mem y z.1.2.2 h1 h0.1 rfl, rfl, rfl, ?_⟩
  rw [hv]
  refine congrArg (Bundle.TotalSpace.mk PUnit.unit) ?_
  exact OrthonormalBasis.sum_repr_symm (halfIntervalFrame n) (WithLp.toLp 2 z.1.2.2)

/-- The framed point at the end of the half-interval is not empty. -/
theorem halfIntervalEnd_nonempty : ((halfIntervalEnd n).cell.1.2 (0 : Fin 1)).Nonempty := by
  refine ⟨(((0, (fun _ => 7 / 8, HigherBord.ExtSimplex.vertex 0)), (0, 0)), ⟨PUnit.unit, 0⟩),
    (HigherBord.StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨rfl, fun i => ?_, rfl, ?_⟩⟩
  · rcases eq_or_ne i 0 with rfl | hi
    · simp [linkIntervals, upperInterval]
      norm_num
    · simp [linkIntervals, Fin.val_ne_zero_iff.2 hi, HigherBord.IntSimplex.unitFamily]
      norm_num
  · simp

/-- With an empty link the cone ends at nothing: none of its strata meets the box of the last
vertex. -/
theorem cone_emptyLink_target (n : ℕ) (j : Fin 2) (z)
    (hz : z ∈ ((emptyLink n).datum.cone (emptyLink n).singularLabel).1.2 j (0 : Fin 1))
    (hbox : z.1.1.2 ∈ HigherBord.boxFamily fun d =>
      (((emptyLink n).datum.cone (emptyLink n).singularLabel).1.1 d).reindex
        (lastVertex n d).toOrderHom) : False := by
  revert hz z
  refine Fin.lastCases ?_ (fun j => ?_) j
  · intro z hz hbox
    rw [show ((emptyLink n).datum.cone (emptyLink n).singularLabel).1.2 (Fin.last 1) 0 = _ from
      (emptyLink n).datum.coneGraphs_last _ 0] at hz
    have h1 : z.1.1.2.1 0 = 1 / 2 := hz.2.2.1 0 Nat.one_pos
    have h := (hbox 0).1
    rw [h1] at h
    simp [coneIntervals, endIntervals, lastVertex, SingularityDatum.cone, morphismIndex,
      HigherBord.IntSimplex.reindex] at h
    replace h : (if (1 : Fin 2) = 0 then (0 : ℝ) else 3 / 4) < 2⁻¹ := h
    norm_num at h
  · intro z hz hbox
    rw [show ((emptyLink n).datum.cone (emptyLink n).singularLabel).1.2 j.castSucc 0 = _ from
      (emptyLink n).datum.coneGraphs_castSucc _ j 0] at hz
    obtain ⟨s, -, w, ⟨v, hv, -⟩, -⟩ := hz
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    have h : v ∈ (Link.baseDatum (0 : Fin (n + 1))).baseGraph (Link.regularLabel 0) ''
        (emptyLink n).cell.1.2 (0 : Fin 1) :=
      (congrFun (SingularityDatum.baseInclusion_graphs (Link.baseDatum (0 : Fin (n + 1)))
        (Link.regularLabel 0) _ (emptyLink n).cell).2.1 0).subset hv
    obtain ⟨u, hu, -⟩ := h
    obtain ⟨β, -⟩ := Set.mem_iUnion.1 hu
    exact β.elim0

/-- **Non-example.** With an empty link no map sends the cone to the half-interval: its target is
empty, the target of the half-interval is not. -/
theorem not_sends_emptyLink (f : (emptyLink n).datum.bord ⟶ freeBoundaryBord n) :
    ¬ SendsConeToHalfInterval (emptyLink n) (𝟙 _) f := by
  rw [sendsConeToHalfInterval_id_iff]
  refine mk_ne_halfIntervalCell ?_
  let A := (emptyLink n).datum.bord
  let zero : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ) :=
    SegalGamma.ofFun (m := 1) (m' := 1) fun _ => 0
  let q := ((A.obj (1 : ℕ)).map (lastVertex n).op).app (op ⦋0⦌)
    ((emptyLink n).datum.cone (emptyLink n).singularLabel)
  have hq : ((A.map zero).app (op (zeroIndex (n + 1)))).app (op ⦋0⦌) q = q := by
    refine Subtype.ext (Prod.ext rfl (funext fun j => funext fun β => ?_))
    obtain rfl : β = 0 := Fin.fin_one_eq_zero β
    ext z
    refine iff_of_false (fun h => ?_) fun h => cone_emptyLink_target n j z h.1 h.2
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 h
    obtain ⟨h0, -⟩ := Set.mem_iUnion.1 hβ
    exact (Fin.succ_ne_zero _).symm h0
  have h1 : ((f.app (1 : ℕ)).app (op (zeroIndex (n + 1)))).app (op ⦋0⦌) q =
      (((freeBoundaryBord n).obj (1 : ℕ)).map (lastVertex n).op).app (op ⦋0⦌) (coneImage f) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      ((f.app (1 : ℕ)).naturality (lastVertex n).op) (op ⦋0⦌))
        ((emptyLink n).datum.cone (emptyLink n).singularLabel)
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app
    (NatTrans.congr_app (f.naturality zero) (op (zeroIndex (n + 1)))) (op ⦋0⦌)) q
  show ((((freeBoundaryBord n).obj (1 : ℕ)).map (lastVertex n).op).app (op ⦋0⦌)
    (coneImage f)).1.1.2 0 = ∅
  rw [← h1]
  change ((f.app (1 : ℕ)).app _).app _ (((A.map zero).app _).app _ q) = _ at h2
  rw [hq] at h2
  rw [h2]
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hz
  obtain ⟨h0, -⟩ := Set.mem_iUnion.1 hβ
  exact (Fin.succ_ne_zero _).symm h0

/-- A link without points is the empty link. -/
theorem eq_emptyLink (Y : Link (n + 1) 0) (h : Y.cell.1.2 (0 : Fin 1) = ∅) :
    Y = emptyLink n := by
  obtain ⟨c, hI, hc, hcy⟩ := Y
  have e : c = (emptyLink n).cell := by
    refine Subtype.ext (Prod.ext (hI.trans (emptyLink n).intervals_eq.symm) (funext fun β => ?_))
    obtain rfl : β = 0 := Fin.fin_one_eq_zero β
    refine h.trans (Set.eq_empty_of_forall_notMem fun z hz => ?_).symm
    obtain ⟨γ, -⟩ := Set.mem_iUnion.1 hz
    exact γ.elim0
  subst e
  rfl

/-- A cone can only be sent to the half-interval when the link has points. -/
theorem link_nonempty {f : Y.datum.bord ⟶ freeBoundaryBord n}
    (hf : SendsConeToHalfInterval Y (𝟙 _) f) : (Y.cell.1.2 (0 : Fin 1)).Nonempty := by
  refine Set.nonempty_iff_ne_empty.2 fun h => ?_
  obtain rfl := eq_emptyLink Y h
  exact not_sends_emptyLink f hf

/-- The end of the half-interval is the point as link. -/
theorem isPointLink_halfIntervalEnd (n : ℕ) :
    Test.IsPointLink (halfIntervalEnd n).datum.toShape :=
  Test.isPointLink_of_box (halfIntervalEnd n).datum.isLink
    (linkIntervals (n + 1) (0 : Fin (n + 1)).val) _
    Test.repr_symm_trans_apply fun _ =>
    ⟨WithTopology.toTopology ⊥ (Link.regularLabel 0), rfl⟩

/-- **Example.** With the end of the half-interval as link, forgetting the singular stratum is a
map that sends the cone to the half-interval, in every dimension. -/
theorem exists_sends_halfIntervalEnd (n : ℕ) :
    ∃ f : (halfIntervalEnd n).datum.bord ⟶ freeBoundaryBord n,
      SendsConeToHalfInterval (halfIntervalEnd n) (𝟙 _) f :=
  let X : SingularityDatum (n + 1) 1 := (halfIntervalEnd n).datum
  have : Unique (X.toShape.Label 0) := ⟨⟨⟨Or.inl rfl⟩⟩, fun ⟨_⟩ => rfl⟩
  have : Unique (X.toShape.Label (0 : Fin 1).succ) := ⟨⟨⟨Or.inr rfl⟩⟩, fun ⟨_⟩ => rfl⟩
  ⟨Test.forgetStratum (X := X.toShape) (isPointLink_halfIntervalEnd n),
    sendsConeToHalfInterval_id_iff.2 (Test.π₀_mk_forgetStratum_cone X
      (isPointLink_halfIntervalEnd n) (halfIntervalEnd n).singularLabel)⟩

/-- **Non-example.** With the end of the half-interval as link, a first leg that forgets every
manifold does not send the cone to the half-interval, whatever the second leg. -/
theorem not_forget_first_leg_halfIntervalEnd (n : ℕ)
    (g : (halfIntervalEnd n).datum.bord ⟶ freeBoundaryBord n) :
    ¬ SendsConeToHalfInterval (halfIntervalEnd n) (forgetValues _) g :=
  have ⟨_, hf⟩ := exists_sends_halfIntervalEnd n
  not_forget_first_leg hf g

/-- Forgetting the singular stratum, for the end of the half-interval in dimension one. -/
noncomputable abbrev forgetEnd : (halfIntervalEnd 0).datum.bord ⟶ freeBoundaryBord 0 :=
  let X : SingularityDatum 1 1 := (halfIntervalEnd 0).datum
  have : Unique (X.toShape.Label 0) := ⟨⟨⟨Or.inl rfl⟩⟩, fun ⟨_⟩ => rfl⟩
  have : Unique (X.toShape.Label (0 : Fin 1).succ) := ⟨⟨⟨Or.inr rfl⟩⟩, fun ⟨_⟩ => rfl⟩
  Test.forgetStratum (X := (halfIntervalEnd 0).datum.toShape) (isPointLink_halfIntervalEnd 0)

/-- Its image of the cone is another 1-morphism than the half-interval: the cone has not yet left
the wall where the half-interval has the height `3 / 8`. -/
theorem coneImage_forgetEnd_ne : coneImage forgetEnd ≠ halfIntervalCell 0 := by
  intro h
  let X : SingularityDatum 1 1 := (halfIntervalEnd 0).datum
  have : Unique (X.toShape.Label 0) := ⟨⟨⟨Or.inl rfl⟩⟩, fun ⟨_⟩ => rfl⟩
  have : Unique (X.toShape.Label (0 : Fin 1).succ) := ⟨⟨⟨Or.inr rfl⟩⟩, fun ⟨_⟩ => rfl⟩
  have h1 := (Test.forgetStratum_cone X (isPointLink_halfIntervalEnd 0)
    (halfIntervalEnd 0).singularLabel).symm.trans h
  have h2 := ((Test.graph_eqToHom (morphismIndex_one_eq 0) _).symm.trans
    (congrArg (fun c => c.1.1.2 (0 : Fin 1)) h1)).trans
      (Test.graph_eqToHom (morphismIndex_one_eq 0) (halfInterval 0))
  let y : HigherBord.Total 1 1 0 :=
    (fun _ => 3 / 8, fun _ => 7 / 8, HigherBord.ExtSimplex.vertex 0)
  obtain ⟨z, hz, hzy⟩ := (HigherBord.StrSimplex.graphBox (F := EuclideanSpace ℝ (Fin 1))
    (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
    (halfInterval 0).1.1.1 (ContinuousLinearMap.proj 0) (1 / 2) PUnit.unit
    ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.trans
      (halfIntervalFrame 0).repr.symm.toLinearEquiv)).exists_mem_graphInf_of_mem
    (x := y) ⟨fun i => by
      rw [Fin.fin_one_eq_zero i]
      exact ⟨show (0 : ℝ) < 7 / 8 by norm_num, show (7 / 8 : ℝ) < 1 by norm_num⟩,
      show (3 / 8 : ℝ) = 7 / 8 - 1 / 2 by norm_num⟩
  have h0 : z.1.1.1 0 = 3 / 8 :=
    (congrArg (fun x => x.1 0) hzy).trans (HigherBord.extendZero_one_zero y.1)
  have ht : z.1.1.2.1 0 = 7 / 8 := congrArg (fun x => x.2.1 0) hzy
  have hz' : z ∈ (halfInterval 0).1.1.2 (0 : Fin 1) :=
    ⟨hz, show 0 ≤ z.1.1.1 0 by rw [h0]; norm_num⟩
  obtain ⟨⟨-, -, h3, -⟩, -⟩ := h2.symm.subset hz'
  change z.1.1.1 0 = (1 - _) * (_ - Test.bendHeight _) + _ * (_ / 2) at h3
  rw [HigherBord.ExtSimplex.stepTime_zero, h0, ht, Test.bendHeight_eq,
    Test.bendSide_of_le (by norm_num), Test.bendSide_of_le (by norm_num)] at h3
  norm_num at h3

/-- **Example.** Equality is not needed: forgetting the singular stratum sends the cone to the
half-interval, its image being another 1-morphism of the same component. -/
theorem sends_forgetEnd : SendsConeToHalfInterval (halfIntervalEnd 0) (𝟙 _) forgetEnd :=
  let X : SingularityDatum 1 1 := (halfIntervalEnd 0).datum
  have : Unique (X.toShape.Label 0) := ⟨⟨⟨Or.inl rfl⟩⟩, fun ⟨_⟩ => rfl⟩
  have : Unique (X.toShape.Label (0 : Fin 1).succ) := ⟨⟨⟨Or.inr rfl⟩⟩, fun ⟨_⟩ => rfl⟩
  sendsConeToHalfInterval_id_iff.2 (Test.π₀_mk_forgetStratum_cone X
    (isPointLink_halfIntervalEnd 0) (halfIntervalEnd 0).singularLabel)

/-- Two copies of a `Γ`-object, told apart by a truth value. -/
def twice (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)) :
    SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1) :=
  A ⋙ (Functor.whiskeringRight _ _ _).obj ((SimplicialObject.whiskering (Type) (Type)).obj
    { obj := fun X => X × Bool
      map := fun h => ↾fun p => (h p.1, p.2) })

/-- The map out of two copies given by a map on each. -/
noncomputable def twiceDesc {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)} (a b : A ⟶ B) :
    twice A ⟶ B where
  app m :=
    { app := fun K =>
        { app := fun L => ↾fun p =>
            if p.2 then ((a.app m).app K).app L p.1 else ((b.app m).app K).app L p.1
          naturality := fun L L' g => by
            ext ⟨x, t⟩
            cases t
            exacts [NatTrans.naturality_apply ((b.app m).app K) g x,
              NatTrans.naturality_apply ((a.app m).app K) g x] }
      naturality := fun K K' g => by
        ext L ⟨x, t⟩
        cases t
        exacts [congrArg (fun T => T.app L x) ((b.app m).naturality g),
          congrArg (fun T => T.app L x) ((a.app m).naturality g)] }
  naturality m m' g := by
    ext K L ⟨x, t⟩
    cases t
    exacts [congrArg (fun T => (T.app K).app L x) (b.naturality g),
      congrArg (fun T => (T.app K).app L x) (a.naturality g)]

/-- **Non-example.** One 1-morphism has to do for both legs: a span with one copy over the cone
that goes to nothing, and another over nothing that goes to the half-interval, does not send the
cone to the half-interval. -/
theorem not_twiceDesc_halfIntervalEnd {f : (halfIntervalEnd n).datum.bord ⟶ freeBoundaryBord n}
    (hf : SendsConeToHalfInterval (halfIntervalEnd n) (𝟙 _) f) :
    ¬ SendsConeToHalfInterval (halfIntervalEnd n) (twiceDesc (𝟙 _) (forgetValues _))
      (twiceDesc (f ≫ forgetManifolds n) f) := by
  rintro ⟨⟨x, t⟩, hw, hg⟩
  cases t
  · exact not_forget_first_leg hf f ⟨x, hw, hg⟩
  · exact mk_ne_halfIntervalCell (targetEmpty_forgetManifolds _) hg

/-- The map with a circle for every singular point sends the cone to a 1-morphism with the right
target. -/
theorem target_pointWithCircle :
    SSet.π₀.mk ((((freeBoundaryBord 0).obj (1 : ℕ)).map (lastVertex 0).op).app (op ⦋0⦌)
      (coneImage Test.pointWithCircle)) =
    SSet.π₀.mk ((((freeBoundaryBord 0).obj (1 : ℕ)).map (lastVertex 0).op).app (op ⦋0⦌)
      (halfIntervalCell 0)) :=
  Test.π₀_mk_end_pointWithCircle

/-- **Non-example.** The right target is not enough: with a closed component besides, the image
of the cone is not in the component of the half-interval. -/
theorem not_sends_pointWithCircle :
    ¬ SendsConeToHalfInterval (halfIntervalEnd 0) (𝟙 _) Test.pointWithCircle :=
  fun h => Test.π₀_mk_pointWithCircle_ne (sendsConeToHalfInterval_id_iff.1 h)

end CobordismSingularities.FreeBoundaryComparisonSanity
