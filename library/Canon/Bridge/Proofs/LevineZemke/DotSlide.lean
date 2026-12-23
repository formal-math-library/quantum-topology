/-
A dot slides along a component of a cobordism.
-/
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ClosedPoints
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SameSlot
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FormalChains
import Canon.Other.Proofs.LinkHomology.BarNatan.ToDotted
import Canon.Other.Proofs.LinkHomology.BarNatan.KhovanovTQFT

/-!
# Dots slide along components

A dot on the circle of one end of a component of a cobordism gives the matrix of a dot on any
circle of its other end.  In a filled arc diagram the two circles through a marked point, a closed
arc, or a component of a piece in a hole lie on one component.

## Main results

* `Canon.BarNatan.cobordismCoeff_dot_slide`: the dot slides;
* `Canon.ArcCode.exists_fillCobordism_component`: circles joined by pieces with a common label;
* `Canon.VirtualTangleDiagram.homEntry_eqToHom_joins`: the identity of an unchanged piece joins.
-/

noncomputable section

open Sum CategoryTheory Function

namespace Canon.BarNatan

open ComponentData LinkHomology

variable {S T : Smoothing 0}

/-- A dot on one circle of a component may be moved to a circle at its other end. -/
theorem cobordismCoeff_dot_slide {k : Type*} [CommRing k] (f : Cobordism S T)
    {q : ComponentData (Atom S T)} (hq : q ∈ f.components) {C : S.Circle} {C' : T.Circle}
    (hC : inl C ∈ q.boundary) (hC' : inr (inl C') ∈ q.boundary)
    (x : S.Circle → KhovanovLabel) (y : T.Circle → KhovanovLabel) :
    (if x C = .one then cobordismCoeff k f (update x C .x) y else 0) =
      if y C' = .x then cobordismCoeff k f x (update y C' .one) else 0 := by
  obtain ⟨F, hF⟩ := Multiset.exists_cons_of_mem hq
  have hout : ∀ a ∈ q.boundary, ∀ p ∈ F, a ∉ p.boundary := fun a ha p hp hap => by
    have h := f.countP_eq_one a
    rw [hF, Multiset.countP_cons, if_pos ha] at h
    have := Multiset.countP_pos_of_mem (p := fun r => a ∈ r.boundary) hp hap
    omega
  have value : ∀ (u : S.Circle → KhovanovLabel) (v : T.Circle → KhovanovLabel),
      (∀ c, c ≠ C → u c = x c) → (∀ c, c ≠ C' → v c = y c) →
      cobordismCoeff k f u v = (if q.dots + q.genus + ((if u C = .x then 1 else 0) +
        ((if v C' = .one then 1 else 0) +
          ∑ a ∈ (q.boundary.erase (inl C)).erase (inr (inl C')), labelWeight x y a)) = 1 then
            2 ^ q.genus else 0) * stateValue k (labelWeight x y) F := by
    intro u v hu hv
    have hw : ∀ a, a ≠ inl C → a ≠ inr (inl C') → labelWeight u v a = labelWeight x y a := by
      rintro (c | c | i) h h'
      · exact congrArg (fun l => if l = KhovanovLabel.x then 1 else 0)
          (hu c fun e => h (e ▸ rfl))
      · exact congrArg (fun l => if l = KhovanovLabel.one then 1 else 0)
          (hv c fun e => h' (e ▸ rfl))
      · exact i.elim0
    rw [cobordismCoeff, hF, stateValue_cons, componentValue]
    congr 1
    · rw [← Finset.add_sum_erase _ _ hC, ← Finset.add_sum_erase _ _
        (Finset.mem_erase.2 ⟨inr_ne_inl, hC'⟩)]
      rw [Finset.sum_congr rfl fun a ha => hw a (Finset.ne_of_mem_erase
        (Finset.mem_of_mem_erase ha)) (Finset.ne_of_mem_erase ha)]
      rfl
    · refine stateValue_congr fun p hp a ha => hw a ?_ ?_ <;> rintro rfl
      exacts [hout _ hC p hp ha, hout _ hC' p hp ha]
  rw [value _ y (fun c hc => update_of_ne hc _ _) fun _ _ => rfl,
    value x _ (fun _ _ => rfl) fun c hc => update_of_ne hc _ _, update_self, update_self]
  cases hx : x C <;> cases hy : y C' <;>
    simp only [reduceCtorEq, if_false, if_true, zero_add] <;>
    first
      | rfl
      | rw [if_neg (by omega), zero_mul]

/-- The value of a class of cobordisms between two labellings. -/
def labelValue (x : S.Circle → KhovanovLabel) (y : T.Circle → KhovanovLabel) :
    LocalHom (localRelations ℤ) S T →ₗ[ℤ] ℤ :=
  LinearMap.proj y ∘ₗ LinearMap.applyₗ (Pi.single x 1) ∘ₗ dottedHomMap ℤ S T ∘ₗ localToDotted S T

/-- The label value of a class modulo the local relations is the coefficient of the cobordism. -/
theorem labelValue_localClass (f : Cobordism S T) (x : S.Circle → KhovanovLabel)
    (y : T.Circle → KhovanovLabel) :
    labelValue x y (localClass (localRelations ℤ) f) = cobordismCoeff ℤ f x y := by
  simp [labelValue, cobordismMap]

/-- Renaming the circles at both ends renames the labellings. -/
theorem labelValue_relabel {S' T' : Smoothing 0} (ε : S.Circle ≃ S'.Circle)
    (hm : S'.matching = S.matching) (ε' : T.Circle ≃ T'.Circle) (hm' : T'.matching = T.matching)
    (u : LocalHom (localRelations ℤ) S T) (x : S'.Circle → KhovanovLabel)
    (y : T'.Circle → KhovanovLabel) :
    labelValue x y (localComp (localClass _ (Cobordism.relabel ε.symm hm.symm))
        (localComp u (localClass _ (Cobordism.relabel ε' hm')))) =
      labelValue (x ∘ ε) (y ∘ ε') u := by
  show dottedHomMap ℤ _ _ (localToDotted _ _ _) _ _ = _
  rw [localToDotted_comp, localToDotted_comp, dottedHomMap_comp, dottedHomMap_comp,
    LinearMap.comp_apply, LinearMap.comp_apply, localToDotted_localClass,
    localToDotted_localClass, dottedHomMap_localClass, dottedHomMap_localClass,
    LinkHomology.cobordismMap_relabel]
  refine congrArg (fun w => dottedHomMap ℤ _ _ (localToDotted _ _ u) w (y ∘ ε'))
    (funext fun z => ?_)
  rw [LinkHomology.cobordismMap_relabel, Pi.single_apply, Pi.single_apply]
  exact if_congr ⟨fun e => funext fun c => by simp [← e],
    fun e => funext fun c => by simp [e]⟩ rfl rfl

end Canon.BarNatan

namespace Canon.ArcCode

open BarNatan BarNatan.ComponentData

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (A : ArcCode k l) {S T : ∀ i, Smoothing (k i)}
  (g : ∀ i, Cobordism (S i) (T i))

/-- Labels of the boundary on pieces with a common label lie on one component. -/
theorem exists_fillCobordism_component {a b : Atom (A.fillSmoothing S) (A.fillSmoothing T)}
    {e : A.FillLabel S T} {p p' : ComponentData (A.FillLabel S T)} (hp : p ∈ A.gluingPieces g)
    (hp' : p' ∈ A.gluingPieces g) (ha : inl a ∈ p.boundary) (he : e ∈ p.boundary)
    (he' : e ∈ p'.boundary) (hb : inl b ∈ p'.boundary) :
    ∃ q ∈ (A.fillCobordism g).components, a ∈ q.boundary ∧ b ∈ q.boundary := by
  obtain ⟨Q, hQ, haQ⟩ := exists_mem_amalgamate_iff.2 ⟨p, hp, ha⟩
  refine ⟨_, Multiset.mem_map_of_mem _ hQ, (mem_comap_boundary _).2 haQ,
    (mem_comap_boundary _).2 ?_⟩
  exact mem_boundary_of_share hQ hp' he' hb (mem_boundary_of_share hQ hp ha he haQ)

variable (A : ArcCode k 0) (g : ∀ i, Cobordism (S i) (T i))

/-- The two circles through a marked point lie on one component. -/
theorem exists_fillCobordism_point (z : Point k 0) :
    ∃ q ∈ (A.fillCobordism g).components,
      inl (Smoothing.Component.toCircle (A.pointComponent S z)) ∈ q.boundary ∧
        inr (inl (Smoothing.Component.toCircle (A.pointComponent T z))) ∈ q.boundary := by
  have loop : ∀ U : ∀ i, Smoothing (k i), ∃ C : A.HoleLoop U, z ∈ A.loopPoints U C ∧
      Smoothing.Component.toCircle (A.pointComponent U z) = inr (inl C) := fun U => by
    obtain ⟨L, hL⟩ := exists_eqvGen_loopPoint (D := A) (S := U) (x := z) fun o => o.elim0
    refine ⟨L, ?_, by rw [A.pointComponent_of_loop U hL]; rfl⟩
    rw [loopPoints_eq_orbitSet (loopPoint_mem L)]
    exact BarNatan.mem_orbitSet.2 hL
  obtain ⟨C, hC, eC⟩ := loop S
  obtain ⟨C', hC', eC'⟩ := loop T
  rw [eC, eC']
  exact A.exists_fillCobordism_component g
    (Multiset.mem_add.2 (.inr (A.mem_joiningPieces.2 (.inr (.inr (.inl ⟨C, rfl⟩))))))
    (Multiset.mem_add.2 (.inr (A.mem_joiningPieces.2 (.inr (.inr (.inr ⟨C', rfl⟩))))))
    (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hC))
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hC')) (Finset.mem_insert_self _ _)

/-- The two circles of a closed arc lie on one component. -/
theorem exists_fillCobordism_free (c : Fin A.numFreeCircles) :
    ∃ q ∈ (A.fillCobordism g).components,
      inl (inr (inr c)) ∈ q.boundary ∧ inr (inl (inr (inr c))) ∈ q.boundary := by
  have h := Multiset.mem_add.2 (Or.inr (A.mem_joiningPieces.2 (.inr (.inl ⟨c, rfl⟩))) :
    _ ∈ A.holePieces S T (fun i => (g i).components) ∨ _)
  exact A.exists_fillCobordism_component g h h (Finset.mem_insert_self _ _)
    (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

/-- Circles on one component in a hole lie on one component of the filling. -/
theorem exists_fillCobordism_hole {i : Fin d} {p : ComponentData (Atom (S i) (T i))}
    (hp : p ∈ (g i).components) {C : (S i).Circle} {C' : (T i).Circle}
    (hC : inl C ∈ p.boundary) (hC' : inr (inl C') ∈ p.boundary) :
    ∃ q ∈ (A.fillCobordism g).components,
      inl (inl ⟨i, C⟩) ∈ q.boundary ∧ inr (inl (inl ⟨i, C'⟩)) ∈ q.boundary := by
  have h : p.map (A.holeLabel S T i) ∈ A.gluingPieces g := Multiset.mem_add.2
    (.inl (Multiset.mem_bind.2 ⟨i, by simp, Multiset.mem_map_of_mem _ hp⟩))
  exact A.exists_fillCobordism_component g h h (Finset.mem_image.2 ⟨_, hC, rfl⟩)
    (Finset.mem_image.2 ⟨_, hC, rfl⟩) (Finset.mem_image.2 ⟨_, hC, rfl⟩)
    (Finset.mem_image.2 ⟨_, hC', rfl⟩)

end Canon.ArcCode

namespace Canon.VirtualTangleDiagram

open BarNatan UnorientedVirtualTangleDiagram

/-- The identity of an unchanged piece vanishes or is the class of a cobordism that joins the
components through each point. -/
theorem homEntry_eqToHom_joins {n : ℕ} {P Q : VirtualTangleDiagram n} (h : P = Q)
    (hP : P.IsPlanar) (hQ : Q.IsPlanar) (hb : P.bracket ℤ hP = Q.bracket ℤ hQ)
    (a : Σ s, ((P.bracket ℤ hP).X s).ι) (b : Σ s, ((Q.bracket ℤ hQ).X s).ι) :
    (HomologicalComplex.homEntry (eqToHom hb) a b).1 = 0 ∨
      ∃ g : Cobordism (stateSmoothing hP (summandState a)) (stateSmoothing hQ (summandState b)),
        (HomologicalComplex.homEntry (eqToHom hb) a b).1 = localClass _ g ∧ ∀ w,
          (∃ C C', stateComponent hP (summandState a) w = Smoothing.circleComponent C ∧
              stateComponent hQ (summandState b) (castSpot h.symm w) =
                Smoothing.circleComponent C' ∧
              ∃ p ∈ g.components, inl C ∈ p.boundary ∧ inr (inl C') ∈ p.boundary) ∨
            ∃ o, stateComponent hP (summandState a) w = Smoothing.endComponent o ∧
              stateComponent hQ (summandState b) (castSpot h.symm w) =
                Smoothing.endComponent o := by
  by_cases hs : summandState b = castState h (summandState a)
  swap
  · exact .inl (by rw [(homEntry_eqToHom h hP hQ hb a b).1 hs]; rfl)
  subst h
  obtain ⟨θ, hm, hθ, he, -⟩ := (homEntry_eqToHom rfl hP hQ hb a b).2 hs
  refine .inr ⟨Cobordism.relabel θ hm, by rw [he]; rfl, fun w => ?_⟩
  have hw := hθ w
  rcases Quot.exists_rep (stateComponent hP (summandState a) w) with ⟨C | o, hC⟩
  · refine .inl ⟨C, θ C, hC.symm,
      hw.symm.trans (congrArg (Smoothing.Component.map θ hm) hC.symm), ?_⟩
    refine ⟨ComponentData.map (atomMap (S := stateSmoothing hP (summandState a))
      (T := stateSmoothing hQ (summandState b)) id θ id) (Cobordism.cylinder C), ?_,
      Finset.mem_image.2 ⟨inl C, Finset.mem_insert_self _ _, rfl⟩, Finset.mem_image.2
        ⟨inr (inl C), Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl⟩⟩
    rw [Cobordism.relabel_components]
    exact Multiset.mem_map_of_mem _
      (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ (Finset.mem_univ C))))
  · exact .inr ⟨o, hC.symm, hw.symm.trans (congrArg (Smoothing.Component.map θ hm) hC.symm)⟩

end Canon.VirtualTangleDiagram

end
