import Canon.CobordismProgram.UnitSourceArrows
import Canon.Lemmas.HigherCat.GroupNerveArrows
import Mathlib.Algebra.Category.MonCat.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Coherent maps from a discrete diagram to nerves of monoids

A diagram `P` of monoids gives a diagram of simplicial sets with one vertex, their nerves.  A
homotopy coherent map to it from a discrete diagram `T` assigns to an arrow `α` and an element of
the start the element of the monoid on the edge over `α`; conversely a cocycle of such elements
gives a coherent map, and along an edge between two maps the elements change by a coboundary.

## Main results

* `CobordismSingularities.GroupNerveTarget.exists_edgeElt_eq`: the map of a cocycle.
* `CobordismSingularities.GroupNerveTarget.edgeElt_mul`: the coboundary along an edge.
* `CobordismSingularities.GroupNerveTarget.pairClass_eq_of_π₀`: two arrows whose images of an
  element are images of a trivial start give a class that is constant on path components.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

namespace CobordismSingularities.GroupNerveTarget

variable {D : Type} [SmallCategory D] (T : D ⥤ Type) (P : D ⥤ MonCat.{0})

/-- The diagram of the nerves of the monoids of a diagram. -/
abbrev target : D ⥤ SSet.{0} := P ⋙ MonCat.toCat ⋙ nerveFunctor

/-- A discrete diagram. -/
abbrev source : D ⥤ SSet.{0} := T ⋙ SimplicialObject.const Type

variable {T P} in
/-- The element on the edge over an arrow at an element of its start. -/
noncomputable def edgeElt {F : D ⥤ SSet.{0}} {d d' : D} (α : d ⟶ d') (x : F.obj d _⦋0⦌)
    (v : (coherentNat F (target P)) _⦋0⦌) : P.obj d' :=
  GroupNerve.pathElt (MonoidalClosed.uncurry
    (CobordismProgram.evalEdge (G := target P) α x)) v

variable {T P} in
/-- Along an edge between two maps the elements over an arrow change by the elements that the edge
has at the two ends of the arrow. -/
theorem edgeElt_mul {F : D ⥤ SSet.{0}} {d d' : D} (α : d ⟶ d') (x : F.obj d _⦋0⦌)
    (e : (coherentNat F (target P)) _⦋1⦌) :
    (GroupNerve.elt ((coherentNat.evalAt d' ((F.map α).app _ x)).app _ e) : P.obj d') *
        edgeElt α x ((coherentNat F (target P)).δ 1 e) =
      edgeElt α x ((coherentNat F (target P)).δ 0 e) *
        P.map α (GroupNerve.elt ((coherentNat.evalAt d x).app _ e)) := by
  have h := GroupNerve.pathElt_mul_incl
    (MonoidalClosed.uncurry (CobordismProgram.evalEdge (G := target P) α x)) e
  have h0 := (pathSpace.comp_ev (CobordismProgram.evalEdge (G := target P) α x) 0).symm.trans
    (CobordismProgram.evalEdge_ev_zero α x)
  have h1 := (pathSpace.comp_ev (CobordismProgram.evalEdge (G := target P) α x) 1).symm.trans
    (CobordismProgram.evalEdge_ev_one α x)
  exact (congrArg (fun t => GroupNerve.elt (t.app (op ⦋1⦌) e) * edgeElt α x _) h1.symm :).trans
    (h.trans (congrArg (fun t => edgeElt α x _ * GroupNerve.elt (t.app (op ⦋1⦌) e)) h0 :))

/-- The cocycle equations of elements on the arrows. -/
structure Cocycle where
  /-- The element on an arrow at an element of its start. -/
  elt : ∀ {d d' : D}, (d ⟶ d') → T.obj d → P.obj d'
  id : ∀ (d : D) (x : T.obj d), elt (𝟙 d) x = 1
  comp : ∀ {d d' d'' : D} (α : d ⟶ d') (β : d' ⟶ d'') (x : T.obj d),
    elt (α ≫ β) x = elt β (T.map α x) * P.map β (elt α x)

variable {T P} (h : Cocycle T P)

/-- The element of a cocycle between two vertices of a chain, carried to its end. -/
noncomputable def Cocycle.chainElt {n : ℕ} (σ : ComposableArrows D n) (a : T.obj σ.left)
    {i i' : Fin (n + 1)} (hi : i ≤ i') : P.obj σ.right :=
  P.map (σ.map (homOfLE (Fin.le_last i')))
    (h.elt (σ.map (homOfLE hi)) (T.map (σ.map (homOfLE (Fin.zero_le i))) a))

/-- Between a vertex and itself the element is the unit. -/
theorem Cocycle.chainElt_refl {n : ℕ} (σ : ComposableArrows D n) (a : T.obj σ.left)
    (i : Fin (n + 1)) : h.chainElt σ a (le_refl i) = 1 := by
  show P.map _ (h.elt (σ.map (𝟙 i)) _) = _
  rw [σ.map_id, h.id, map_one]

/-- The elements of consecutive intervals of a chain multiply. -/
theorem Cocycle.chainElt_trans {n : ℕ} (σ : ComposableArrows D n) (a : T.obj σ.left)
    {i i' i'' : Fin (n + 1)} (h₁ : i ≤ i') (h₂ : i' ≤ i'') :
    h.chainElt σ a (h₁.trans h₂) = h.chainElt σ a h₂ * h.chainElt σ a h₁ := by
  unfold Cocycle.chainElt
  rw [show σ.map (homOfLE (h₁.trans h₂)) = σ.map (homOfLE h₁) ≫ σ.map (homOfLE h₂) from
    σ.map_comp _ _, h.comp, map_mul]
  refine congrArg₂ (· * ·) (congrArg (fun t => P.map _ (h.elt _ t)) ?_) ?_
  · exact ((ConcreteCategory.congr_hom (T.map_comp _ _) a).symm.trans
      (congrArg (fun f => T.map f a) (σ.map_comp _ _).symm) :)
  · exact ((ConcreteCategory.congr_hom (P.map_comp _ _) _).symm.trans
      (congrArg (fun f => P.map f (h.elt (σ.map (homOfLE h₁)) _)) (σ.map_comp _ _).symm) :)

/-- The coherent family of a cocycle. -/
noncomputable def Cocycle.family : CoherentFamily (source T) (target P) Δ[0] :=
  fun _ σ =>
    { app := fun q => ↾fun x =>
        { obj := fun _ => SingleObj.star (P.obj σ.right)
          map := fun {j j'} f => h.chainElt σ x.1
            ((SSet.stdSimplex.objEquiv x.2.1).toOrderHom.monotone (leOfHom f))
          map_id := fun j => h.chainElt_refl σ x.1 _
          map_comp := fun f g => h.chainElt_trans σ x.1 _ _ }
      naturality := fun q q' f => by
        refine ConcreteCategory.hom_ext _ _ fun ⟨a, t, u⟩ => ?_
        exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl }

/-- The family of a cocycle is coherent. -/
theorem Cocycle.family_isCoherent : h.family.IsCoherent := by
  intro k n θ σ
  ext q ⟨a, t, u⟩
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun j j' f => heq_of_eq ?_
  let i := (SSet.stdSimplex.objEquiv t).toOrderHom j
  refine ((ConcreteCategory.congr_hom (P.map_comp _ _).symm _).trans ?_ :)
  refine congrArg₂ (fun (φ : σ.obj (θ.toOrderHom _) ⟶ σ.right) y => P.map φ y)
    (σ.map_comp _ _).symm (congrArg (h.elt _) ?_)
  exact ((ConcreteCategory.congr_hom (T.map_comp _ _) a).symm.trans
    (congrArg (fun φ => T.map φ a) (σ.map_comp _ _).symm) :)

/-- A cocycle is the elements on the edges of some coherent map. -/
theorem exists_edgeElt_eq :
    ∃ v : (coherentNat (source T) (target P)) _⦋0⦌,
      ∀ {d d' : D} (α : d ⟶ d') (x : T.obj d), edgeElt (F := source T) α x v = h.elt α x := by
  refine ⟨⟨h.family, h.family_isCoherent⟩, fun {d d'} α x => ?_⟩
  show P.map ((ComposableArrows.mk₁ α).map (homOfLE (le_refl (1 : Fin 2))))
    (h.elt α (T.map ((ComposableArrows.mk₁ α).map (homOfLE (le_refl (0 : Fin 2)))) x)) = _
  erw [(ComposableArrows.mk₁ α).map_id, (ComposableArrows.mk₁ α).map_id, T.map_id, P.map_id]
  rfl

/-- The map of a natural transformation has the unit on every edge. -/
theorem edgeElt_ofNatTrans {F : D ⥤ SSet.{0}} (η : F ⟶ target P) {d d' : D} (α : d ⟶ d')
    (x : F.obj d _⦋0⦌) : edgeElt α x (coherentNat.ofNatTrans η) = 1 := by
  show GroupNerve.elt ((η.app d').app (op ⦋1⦌) ((F.map _).app _ ((F.obj d).map _ x))) = _
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
  exact GroupNerve.elt_σ_zero _

section Pair

variable {T : D ⥤ Type} {d d₀ d' : D} (α : Fin 2 → (d ⟶ d')) (β : d₀ ⟶ d') (g : T.obj d)
  (y : Fin 2 → T.obj d₀) (χ : P.obj d' →* Multiplicative (ZMod 2))

/-- The class of a map at two arrows `α 0` and `α 1` with start `g` and an arrow `β` with starts
`y 0` and `y 1`: the elements on the four edges, read by `χ`. -/
noncomputable def pairClass (w : (coherentNat (source T) (target P)) _⦋0⦌) : ZMod 2 :=
  Multiplicative.toAdd
    (χ (edgeElt (F := source T) (α 1) g w * edgeElt (F := source T) β (y 1) w *
      (edgeElt (F := source T) (α 0) g w * edgeElt (F := source T) β (y 0) w)))

/-- When the two arrows end where `β` does and `χ` does not see the start of `β` nor tell the
starts of `α 0` and `α 1` apart, the class is constant on path components. -/
theorem pairClass_eq_of_π₀ (hy : ∀ v, T.map (α v) g = T.map β (y v))
    (hβ : ∀ s, χ (P.map β s) = 1) (hα : ∀ s, χ (P.map (α 1) s) = χ (P.map (α 0) s))
    {w w' : (coherentNat (source T) (target P)) _⦋0⦌} (h : SSet.π₀.mk w = SSet.π₀.mk w') :
    pairClass α β g y χ w = pairClass α β g y χ w' := by
  refine congrArg (SSet.π₀.lift (pairClass α β g y χ) fun a b e => ?_) h
  have key : ∀ v, Multiplicative.toAdd (χ (edgeElt (F := source T) (α v) g
        ((coherentNat _ _).δ 1 e.edge) * edgeElt (F := source T) β (y v)
        ((coherentNat _ _).δ 1 e.edge))) =
      Multiplicative.toAdd (χ (edgeElt (F := source T) (α v) g ((coherentNat _ _).δ 0 e.edge) *
        edgeElt (F := source T) β (y v) ((coherentNat _ _).δ 0 e.edge))) +
      Multiplicative.toAdd (χ (P.map (α 0)
        (GroupNerve.elt ((coherentNat.evalAt (F := source T) d g).app _ e.edge)))) := fun v => by
    have h1 := congrArg χ (edgeElt_mul (F := source T) (P := P) (α v) g e.edge)
    have h2 := congrArg χ (edgeElt_mul (F := source T) (P := P) β (y v) e.edge)
    have hv : ((source T).map (α v)).app (op ⦋0⦌) g = ((source T).map β).app _ (y v) := hy v
    rw [hv] at h1
    have hv' : ∀ s, χ (P.map (α v) s) = χ (P.map (α 0) s) := fun s => by
      fin_cases v
      · rfl
      · exact hα s
    rw [map_mul, map_mul, hv'] at h1
    rw [map_mul, map_mul, hβ] at h2
    have h1' := congrArg Multiplicative.toAdd h1
    have h2' := congrArg Multiplicative.toAdd h2
    rw [toAdd_mul, toAdd_mul] at h1' h2'
    rw [toAdd_one] at h2'
    rw [map_mul χ, map_mul χ, toAdd_mul, toAdd_mul]
    have algebra : ∀ b A A' U U' s : ZMod 2, b + A = A' + s → b + U = U' + 0 →
        A + U = A' + U' + s := by decide
    exact algebra _ _ _ _ _ _ h1' h2'
  have algebra : ∀ p q s : ZMod 2, (p + s) + (q + s) = p + q := by decide
  refine (congrArg (pairClass α β g y χ) e.src_eq.symm).trans
    (Eq.trans ?_ (congrArg (pairClass α β g y χ) e.tgt_eq))
  unfold pairClass
  rw [map_mul χ (_ * _), map_mul χ (_ * _), toAdd_mul, toAdd_mul, key, key]
  exact algebra _ _ _

/-- A natural transformation has the class `0`. -/
theorem pairClass_ofNatTrans (η : source T ⟶ target P) :
    pairClass α β g y χ (coherentNat.ofNatTrans η) = 0 := by
  simp only [pairClass, edgeElt_ofNatTrans, mul_one, map_one, toAdd_one]

end Pair

end CobordismSingularities.GroupNerveTarget
