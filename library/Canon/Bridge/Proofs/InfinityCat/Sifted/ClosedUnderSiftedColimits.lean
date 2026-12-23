import Canon.Bridge.Proofs.Export.Higher.Cofinal
import Canon.Bridge.Proofs.InfinityCat.Sifted.SpacesProducts
import Canon.InfinityCat.SiftedCocompletion
import Canon.Lemmas.InfinityCat.DiscreteCoproductCriterion
import Canon.Lemmas.InfinityCat.EvalAtEdge
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.OppositeProducts
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# The sifted cocompletion is closed under sifted colimits

Colimits of presheaves are computed at each object, and a presheaf turns the coproduct of a finite
family into a product exactly when the edges of the coproduct go to a product in the homotopy
category of spaces. As sifted colimits of spaces commute with finite products, the presheaves
with this property are closed under small sifted colimits.

See more: Lurie, *Higher topos theory*, Proposition 5.5.8.10 (4).

## Main results

* `InfinityCat.isClosedUnderSiftedColimits_siftedCocompletion`.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Limits Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat.DiscreteDiagram (sset)

noncomputable section

namespace InfinityCat

open MapEdge (component)

section

variable {B : SSet.{w + 1}} [Quasicategory B] {S : Type (w + 1)}

/-- A cocone on a discrete diagram in the opposite of a quasicategory with its colimit is a
colimit cocone exactly when its edges, turned round, form a product in the homotopy category. -/
theorem isColimitCocone_iff_nonempty_isLimit_fan
    (hB : HasColimitsOfShape (sset S) B.op) {c : sset S ⊗ Δ[1] ⟶ B.op}
    {z : B _⦋0⦌} (c₁ : ι₁ ≫ c = SSet.const (opObjEquiv.symm z)) {x : S → B _⦋0⦌}
    (e : ∀ s, SSet.Edge z (x s))
    (hx : ∀ s : (sset S) _⦋0⦌, (ι₀ ≫ c).app _ s = opObjEquiv.symm (x s))
    (he : ∀ s : (sset S) _⦋0⦌,
      (component c rfl rfl s).edge = (oppositeEdge (e s)).edge) :
    IsColimitCocone c (opObjEquiv.symm z) ↔
      Nonempty (IsLimit (Fan.mk _ fun s => homotopyHom (e s))) := by
  have : Quasicategory B.op := JoyalHorn.quasicategory_op
  rw [nonempty_isLimit_fan_iff_oppositeEdge]
  have key : ∀ s : (sset S) _⦋0⦌, eqToHom (congrArg homotopyObj (hx s)).symm ≫
      homotopyHom (DiscreteDiagram.edgeAt c s (a := (ι₀ ≫ c).app _ s)
        (b := opObjEquiv.symm z) rfl (by rw [c₁, SSet.const_app_vertex])) =
        homotopyHom (oppositeEdge (e s)) := fun s => by
    have h := TwoCells.eqToHom_homMk_eqToHom (DiscreteDiagram.edgeAt c s
      (a := (ι₀ ≫ c).app _ s) (b := opObjEquiv.symm z) rfl
      (by rw [c₁, SSet.const_app_vertex])).toTruncated (oppositeEdge (e s)).toTruncated (he s)
      (congrArg homotopyObj (hx s)).symm rfl
    simpa using h
  let φ : Discrete.functor (fun s : (sset S) _⦋0⦌ => homotopyObj ((ι₀ ≫ c).app _ s)) ≅
      Discrete.functor fun s : S => homotopyObj (opObjEquiv.symm (x s)) :=
    Discrete.natIso fun s => eqToIso (congrArg homotopyObj (hx s.as))
  let L : Cofan fun s : (sset S) _⦋0⦌ => homotopyObj ((ι₀ ≫ c).app _ s) :=
    Cofan.mk _ fun s => homotopyHom (DiscreteDiagram.edgeAt c s (a := (ι₀ ≫ c).app _ s)
      (b := opObjEquiv.symm z) rfl (by rw [c₁, SSet.const_app_vertex]))
  let R := Cofan.mk _ fun s : S => homotopyHom (oppositeEdge (e s))
  have hLR : (Cocone.precompose φ.inv).obj L ≅ R :=
    Cocone.ext (Iso.refl _) fun ⟨s⟩ => (Category.comp_id _).trans (key s)
  constructor
  · intro hc
    obtain ⟨hL⟩ := DiscreteDiagram.nonempty_isColimit_cofan hc
    exact ⟨((IsColimit.precomposeInvEquiv φ L).symm hL).ofIsoColimit hLR⟩
  · rintro ⟨hR⟩
    obtain ⟨h, y, h₀, hh⟩ := hB (ι₀ ≫ c)
    refine DiscreteDiagram.isColimitCocone_of_isColimit_cofan hh h₀.symm c₁ ?_
    have gen : ∀ (r : sset S ⟶ B.op) (hr : r = ι₀ ≫ c),
        IsColimit (Cofan.mk (homotopyObj (opObjEquiv.symm z)) fun s : (sset S) _⦋0⦌ =>
          homotopyHom (DiscreteDiagram.edgeAt c s (a := r.app _ s)
            (b := opObjEquiv.symm z) (by rw [hr]) (by rw [c₁, SSet.const_app_vertex]))) := by
      intro r hr
      subst hr
      exact IsColimit.precomposeInvEquiv φ L (hR.ofIsoColimit hLR.symm)
    exact gen _ h₀

end

/-- The value at a vertex of a functor is the value of the evaluation. -/
theorem evalAt_app_eq_homOfVertex {D E : SSet.{w + 1}} (v : D _⦋0⦌)
    (t : ((ihom D).obj E) _⦋0⦌) : (SSet.evalAt E v).app _ t = (homOfVertex t).app _ v := by
  have h := congrArg SSet.yonedaEquiv (comp_evalAt (SSet.yonedaEquiv.symm t) v)
  have e : SSet.yonedaEquiv (SSet.yonedaEquiv.symm t ≫ SSet.evalAt E v) =
      (SSet.evalAt E v).app _ t :=
    congrArg ((SSet.evalAt E v).app _) (SSet.yonedaEquiv.apply_symm_apply t)
  refine e.symm.trans (h.trans ?_)
  refine congrArg ((MonoidalClosed.uncurry (SSet.yonedaEquiv.symm t)).app _) (Prod.ext ?_ ?_)
  · exact SSet.const_app_vertex v (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{w + 1})))
  · exact stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- A family of maps out of an object is a product exactly when the family reindexed by a lifted
index is one. -/
theorem nonempty_isLimit_fan_ulift_iff {D : Type*} [Category D] {I : Type} {z : D} {x : I → D}
    (f : ∀ i, z ⟶ x i) :
    Nonempty (IsLimit (Fan.mk z fun i : ULift.{w + 1} I => f i.down)) ↔
      Nonempty (IsLimit (Fan.mk z f)) := by
  let ψ := Discrete.equivalence (Equiv.ulift.{w + 1} (α := I))
  have i : (Fan.mk z f).whisker ψ.functor ≅ Fan.mk z fun i : ULift.{w + 1} I => f i.down :=
    Cone.ext (Iso.refl _) fun ⟨s⟩ => (Category.id_comp _).symm
  exact ⟨fun ⟨l⟩ => ⟨IsLimit.ofWhiskerEquivalence ψ (l.ofIsoLimit i.symm)⟩,
    fun ⟨l⟩ => ⟨(IsLimit.whiskerEquivalence l ψ).ofIsoLimit i⟩⟩

/-- The opposite of a map out of `A` turns a finite coproduct of `A.op` into a coproduct exactly
when the map turns the edges of the coproduct, read in `A`, into a product in the homotopy
category. -/
theorem mapsToColimit_iff_nonempty_isLimit_fan {A B : SSet.{w + 1}} [Quasicategory B]
    (hB : HasFiniteCoproducts B.op) (F : A ⟶ B) {J : SSet.{w + 1}} [J.Finite]
    [J.HasDimensionLT 1] {q : J ⟶ A.op} (d : (SSet.coconeSpace q) _⦋0⦌) {n : ℕ}
    (e : sset (ULift.{w + 1} (Fin n)) ≅ J) {z : B _⦋0⦌} {x : Fin n → B _⦋0⦌}
    (η : ∀ s, SSet.Edge z (x s))
    (hz : F.app _ (opObjEquiv (coconeApex d)) = z)
    (hx : ∀ s : ULift.{w + 1} (Fin n), F.app _ (opObjEquiv
      ((ι₀ ≫ e.hom ▷ Δ[1] ≫ coconeCylinder d).app (op ⦋0⦌) s)) = x s.down)
    (hη : ∀ s : ULift.{w + 1} (Fin n), F.app _ (opObjEquiv
      (component (e.hom ▷ Δ[1] ≫ coconeCylinder d) rfl rfl s).edge) = (η s.down).edge) :
    MapsToColimit (opFunctor.map F) d ↔
      Nonempty (IsLimit (Fan.mk _ fun s => homotopyHom (η s))) := by
  have : Quasicategory B.op := JoyalHorn.quasicategory_op
  have hd₁ : ι₁ ≫ coconeCylinder d ≫ opFunctor.map F =
      SSet.const ((opFunctor.map F).app _ (coconeApex d)) := by
    rw [← Category.assoc, ι₁_coconeCylinder, const_comp]
  have hB' : HasColimitsOfShape (sset (ULift.{w + 1} (Fin n))) B.op := by
    intro r
    obtain ⟨c, hc⟩ := hB J (e.inv ≫ r)
    refine ⟨e.hom ▷ Δ[1] ≫ coconeCylinder c, coconeApex c, ?_, ?_⟩
    · rw [ι₀_comp_assoc, ι₀_coconeCylinder, e.hom_inv_id_assoc]
    · rw [isColimitCocone_iff_isColimitCylinder,
        IsColimitCylinder.precomp_iff_rightAnodyne (ι₁_coconeCylinder c) e.hom
          (rightAnodyne.of_isIso _), ← isColimitCocone_iff_isColimitCylinder]
      exact isColimitCocone_of_sset hc
  rw [mapsToColimit_iff_isColimitCocone, isColimitCocone_iff_isColimitCylinder,
    ← IsColimitCylinder.precomp_iff_rightAnodyne hd₁ e.hom (rightAnodyne.of_isIso _),
    ← Category.assoc, ← isColimitCocone_iff_isColimitCylinder,
    show (opFunctor.map F).app _ (coconeApex d) = opObjEquiv.symm z from
      congrArg opObjEquiv.symm hz]
  refine (isColimitCocone_iff_nonempty_isLimit_fan hB'
    (c := (e.hom ▷ Δ[1] ≫ coconeCylinder d) ≫ opFunctor.map F) ?_
    (x := fun s => x s.down) (fun s => η s.down) (fun s => ?_) (fun s => ?_)).trans
      (nonempty_isLimit_fan_ulift_iff fun s => homotopyHom (η s))
  · rw [← Category.assoc, ι₁_comp_assoc, ι₁_coconeCylinder, comp_const, const_comp]
    exact congrArg SSet.const (congrArg opObjEquiv.symm hz)
  · exact congrArg opObjEquiv.symm (hx s)
  · exact congrArg opObjEquiv.symm (hη s)

/-- The sifted cocompletion is closed under small sifted colimits of presheaves. -/
theorem isClosedUnderSiftedColimits_siftedCocompletion {C : SSet.{w + 1}}
    (hS : SSet.IsCocomplete.{w} kanComplexNerve.{w})
    (hSop : HasFiniteCoproducts kanComplexNerve.{w}.op) :
    IsClosedUnderSiftedColimits.{w} (siftedCocompletion C) := by
  have : Quasicategory kanComplexNerve.{w} := CoherentNerve.quasicategory_simplicialNerve
  have : Quasicategory kanComplexNerve.{w}.op := JoyalHorn.quasicategory_op
  intro K hsmall hK p c hc
  refine (vertex_mem_fullSubcomplex_iff (P := {F | PreservesFiniteCoproducts
    (opFunctor.map (homOfVertex F))}) _).2 ?_
  intro J _ _ q d hd
  let h := coconeCylinder c
  let X := coconeApex c
  have hh : IsColimitCocone h X := isColimitCocone_of_sset hc
  obtain ⟨n, ⟨e⟩⟩ := DiscreteDiagram.exists_iso_sset_fin J
  let k := e.hom ▷ Δ[1] ≫ coconeCylinder d
  let a : C.op _⦋0⦌ := opObjEquiv (coconeApex d)
  let b : ULift.{w + 1} (Fin n) → C.op _⦋0⦌ := fun s =>
    opObjEquiv ((ι₀ ≫ k).app (op ⦋0⦌) s)
  have hk : ι₁ ≫ k = SSet.const (coconeApex d) := by
    rw [ι₁_comp_assoc, ι₁_coconeCylinder, comp_const]
  have htgt : ∀ s, (ι₁ ≫ k).app (op ⦋0⦌) s = coconeApex d := fun s => by
    rw [hk, SSet.const_app_vertex]
  let ε : ∀ s, SSet.Edge (X := C.op) a (b s) := fun s =>
    unoppositeEdge (SSet.Edge.mk (component k rfl rfl s).edge (component k rfl rfl s).src_eq
      ((component k rfl rfl s).tgt_eq.trans (htgt s)))
  -- evaluation at the vertices and along the edges
  let T := SSet.presheaves.{w} C
  let g₀ : T ⟶ kanComplexNerve.{w} := SSet.evalAt _ a
  let g : Fin n → (T ⟶ kanComplexNerve.{w}) := fun s => SSet.evalAt _ (b ⟨s⟩)
  let α : Fin n → (T ⊗ Δ[1] ⟶ kanComplexNerve.{w}) := fun s => evalAtEdge _ (ε ⟨s⟩)
  have α₀ : ∀ s, ι₀ ≫ α s = g₀ := fun s => ι₀_evalAtEdge _ (ε ⟨s⟩)
  have α₁ : ∀ s, ι₁ ≫ α s = g s := fun s => ι₁_evalAtEdge _ (ε ⟨s⟩)
  -- preservation of the coproduct, in the homotopy category of spaces
  have crit : ∀ t : T _⦋0⦌, MapsToColimit (opFunctor.map (homOfVertex t)) d ↔
      Nonempty (IsLimit (Fan.mk _ fun s => homotopyHom (component (α s) (α₀ s) (α₁ s) t))) :=
    fun t => mapsToColimit_iff_nonempty_isLimit_fan hSop (homOfVertex t) d e
      (fun s => component (α s) (α₀ s) (α₁ s) t) (evalAt_app_eq_homOfVertex a t).symm
      (fun s => (evalAt_app_eq_homOfVertex (b s) t).symm)
      (fun s => (component_evalAtEdge _ (ε s) t).symm)
  -- products pass to the colimit
  refine (crit X).2 ?_
  have hK' : SSet.IsSifted_o K := ⟨hK.1, (Export.isCofinal_iff_o _).1 hK.2⟩
  have hev : ∀ v : C.op _⦋0⦌,
      IsColimitCocone (h ≫ SSet.evalAt kanComplexNerve.{w} v)
        ((SSet.evalAt kanComplexNerve.{w} v).app _ X) := fun v =>
    hh.evalAt (fun v' => hasColimitsOfShape_of_isCocomplete hS hsmall _) v
  refine nonempty_isLimit_fan_apex hK' hh.1 (hev a) g (fun s => hev _) α α₀ α₁ fun j => ?_
  refine (crit _).1 ?_
  have hj : (ι₀ ≫ h).app _ j = ((p.app _ j).1 : T _⦋0⦌) := by
    rw [ι₀_coconeCylinder]
    rfl
  rw [hj]
  exact (vertex_mem_fullSubcomplex_iff (P := {F | PreservesFiniteCoproducts
    (opFunctor.map (homOfVertex F))}) _).1 (p.app _ j).2 J q d hd

end InfinityCat

end
