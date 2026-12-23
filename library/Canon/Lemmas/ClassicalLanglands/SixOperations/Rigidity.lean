import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Topology.Irreducible
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Rigid sheaves on a space with open irreducible components

On a space whose irreducible components are open, such as the space of a smooth scheme, a sheaf of
sets that is locally non-empty and whose restrictions between non-empty irreducible opens with
sections are bijective has a global section.

Applied to the sheaf of isomorphisms between two sheaves of bimodules, whose automorphisms over an
irreducible open are the constants of a fixed group, this says that locally isomorphic bimodules
are isomorphic.  This is how the comparisons between transfer bimodules of differential operators
are found without a formula for them.

## Main results

* `TopCat.Sheaf.nonempty_sections_of_bijective_restriction`.
* `TopCat.Sheaf.bijective_restriction_of_torsor`: the hypothesis holds for torsors under
  constants.
* `TopCat.Sheaf.nonempty_sections_of_torsor`.
-/

universe u v

open CategoryTheory TopologicalSpace Opposite

namespace TopCat.Sheaf

variable {X : TopCat.{u}} (F : TopCat.Sheaf (Type u) X)

/-- An open irreducible component contains every irreducible component meeting it. -/
theorem irreducibleComponent_eq_of_mem
    (hopen : ∀ Z ∈ irreducibleComponents X, IsOpen Z) {x w : X}
    (hw : w ∈ irreducibleComponent x) : irreducibleComponent w = irreducibleComponent x := by
  have hsub : irreducibleComponent w ⊆ irreducibleComponent x :=
    (subset_closure_inter_of_isPreirreducible_of_isOpen
      isIrreducible_irreducibleComponent.isPreirreducible
      (hopen _ (irreducibleComponent_mem_irreducibleComponents x))
      ⟨w, mem_irreducibleComponent, hw⟩).trans
      ((closure_mono Set.inter_subset_right).trans
        isClosed_irreducibleComponent.closure_subset)
  exact Set.Subset.antisymm hsub
    ((irreducibleComponent_mem_irreducibleComponents w).2 isIrreducible_irreducibleComponent hsub)

/-- **A rigid locally non-empty sheaf has a global section.** -/
theorem nonempty_sections_of_bijective_restriction
    (hopen : ∀ Z ∈ irreducibleComponents X, IsOpen Z)
    (hloc : ∀ x : X, ∃ U : Opens X, x ∈ U ∧ Nonempty (F.1.obj (op U)))
    (hbij : ∀ (U V : Opens X) (i : V ⟶ U), IsPreirreducible (U : Set X) → (V : Set X).Nonempty →
      Nonempty (F.1.obj (op U)) → Function.Bijective (F.1.map i.op)) :
    Nonempty (F.1.obj (op (⊤ : Opens X))) := by
  classical
  choose U' hxU' hU' using hloc
  let Z : X → Opens X := fun x => ⟨irreducibleComponent x,
    hopen _ (irreducibleComponent_mem_irreducibleComponents x)⟩
  let U : X → Opens X := fun x => U' x ⊓ Z x
  have hxU : ∀ x, x ∈ U x := fun x => ⟨hxU' x, mem_irreducibleComponent⟩
  have hU : ∀ x, Nonempty (F.1.obj (op (U x))) := fun x =>
    ⟨F.1.map (homOfLE inf_le_left : U x ⟶ U' x).op (hU' x).some⟩
  have hirr : ∀ x (V : Opens X), V ≤ U x → IsPreirreducible (V : Set X) := fun x V hV =>
    isIrreducible_irreducibleComponent.isPreirreducible.open_subset V.isOpen
      fun _ hw => (hV hw).2
  -- one base point in each component
  let b : X → X := fun x => (isIrreducible_irreducibleComponent (x := x)).nonempty.some
  have hb : ∀ x, irreducibleComponent (b x) = irreducibleComponent x := fun x =>
    irreducibleComponent_eq_of_mem hopen
      (isIrreducible_irreducibleComponent (x := x)).nonempty.some_mem
  have hbeq : ∀ {x y : X}, irreducibleComponent x = irreducibleComponent y → b x = b y :=
    fun {x y} h => by
      have h' : ∀ (s t : Set X) (hs : s.Nonempty) (ht : t.Nonempty), s = t → hs.some = ht.some :=
        fun s t hs ht e => by subst e; rfl
      exact h' _ _ _ _ h
  have hmeet : ∀ x, ((U x ⊓ U (b x) : Opens X) : Set X).Nonempty := fun x => by
    obtain ⟨w, -, hw⟩ := (isIrreducible_irreducibleComponent (x := x)).isPreirreducible
      (U x) (U (b x)) (U x).isOpen (U (b x)).isOpen ⟨x, mem_irreducibleComponent, hxU x⟩
      ⟨b x, by rw [← hb x]; exact mem_irreducibleComponent, hxU (b x)⟩
    exact ⟨w, hw⟩
  let base : ∀ x, F.1.obj (op (U x)) := fun x => (hU x).some
  -- transport the base section of the component to `U x`
  have hsurj : ∀ x, ∃ q : F.1.obj (op (U x)),
      F.1.map (homOfLE inf_le_left : U x ⊓ U (b x) ⟶ U x).op q =
        F.1.map (homOfLE inf_le_right : U x ⊓ U (b x) ⟶ U (b x)).op (base (b x)) := fun x =>
    (hbij _ _ _ (hirr x _ le_rfl) (hmeet x) (hU x)).2 _
  choose q hq using hsurj
  have hbase : ∀ (p p' : X) (_ : p = p') (W : Opens X) (i : W ⟶ U p) (i' : W ⟶ U p'),
      F.1.map i.op (base p) = F.1.map i'.op (base p') := fun p p' e W i i' => by
    subst e; rw [Subsingleton.elim i i']
  have key : ∀ x y, F.1.map (homOfLE inf_le_left : U x ⊓ U y ⟶ U x).op (q x) =
      F.1.map (homOfLE inf_le_right : U x ⊓ U y ⟶ U y).op (q y) := by
    intro x y
    by_cases hne : ((U x ⊓ U y : Opens X) : Set X).Nonempty
    · obtain ⟨w, hwx, hwy⟩ := hne
      have hxy : b x = b y := hbeq ((irreducibleComponent_eq_of_mem hopen hwx.2).symm.trans
        (irreducibleComponent_eq_of_mem hopen hwy.2))
      let W : Opens X := U x ⊓ U y ⊓ U (b x)
      have hW : (W : Set X).Nonempty := by
        obtain ⟨v, -, hv⟩ := (isIrreducible_irreducibleComponent (x := x)).isPreirreducible
          (U x ⊓ U y : Opens X) (U (b x)) (U x ⊓ U y).isOpen (U (b x)).isOpen
          ⟨w, hwx.2, hwx, hwy⟩ ⟨b x, by rw [← hb x]; exact mem_irreducibleComponent, hxU (b x)⟩
        exact ⟨v, hv⟩
      refine (hbij _ W (homOfLE inf_le_left) (hirr x _ inf_le_left) hW
        ⟨F.1.map (homOfLE inf_le_left : U x ⊓ U y ⟶ U x).op (q x)⟩).1 ?_
      have hx := congrArg (F.1.map (homOfLE (inf_le_inf_right _ inf_le_left) :
        W ⟶ U x ⊓ U (b x)).op) (hq x)
      have hy := congrArg (F.1.map (homOfLE (inf_le_inf inf_le_right (hxy ▸ le_rfl)) :
        W ⟶ U y ⊓ U (b y)).op) (hq y)
      simp only [← Functor.map_comp_apply, ← op_comp] at hx hy ⊢
      exact hx.trans (Eq.trans (hbase _ _ hxy _ _ _) hy.symm)
    · have : U x ⊓ U y = ⊥ := Opens.ext (Set.not_nonempty_iff_eq_empty.1 hne)
      exact F.eq_of_locally_eq' (fun i : Empty => i.elim) _ (fun i => i.elim)
        (by rw [this]; exact bot_le) _ _ fun i => i.elim
  obtain ⟨s, -⟩ := F.existsUnique_gluing' U ⊤ (fun x => homOfLE le_top)
    (fun x _ => Opens.mem_iSup.2 ⟨x, hxU x⟩) q fun x y => key x y
  exact ⟨s⟩

/-- If, on the non-empty irreducible opens with sections, a fixed monoid acts simply transitively
and compatibly with restriction, then restrictions between them are bijective. -/
theorem bijective_restriction_of_torsor {C : Type v} [Monoid C]
    [∀ U : Opens X, MulAction C (F.1.obj (op U))]
    (hres : ∀ (U V : Opens X) (i : V ⟶ U) (c : C) (s : F.1.obj (op U)),
      F.1.map i.op (c • s) = c • F.1.map i.op s)
    (htors : ∀ U : Opens X, IsPreirreducible (U : Set X) → (U : Set X).Nonempty →
      ∀ s : F.1.obj (op U), Function.Bijective fun c : C => c • s)
    (U V : Opens X) (i : V ⟶ U) (hU : IsPreirreducible (U : Set X)) (hV : (V : Set X).Nonempty)
    (hs : Nonempty (F.1.obj (op U))) : Function.Bijective (F.1.map i.op) := by
  obtain ⟨s⟩ := hs
  have hUne : (U : Set X).Nonempty := hV.mono i.le
  have hVirr : IsPreirreducible (V : Set X) := hU.open_subset V.isOpen i.le
  refine ⟨fun a a' ha => ?_, fun t => ?_⟩
  · obtain ⟨c, rfl⟩ := (htors U hU hUne s).2 a
    obtain ⟨c', rfl⟩ := (htors U hU hUne s).2 a'
    rw [hres, hres] at ha
    exact congrArg (· • s) ((htors V hVirr hV _).1 ha)
  · obtain ⟨c, hc⟩ := (htors V hVirr hV (F.1.map i.op s)).2 t
    exact ⟨c • s, (hres U V i c s).trans hc⟩

/-- **Rigidity.**  A locally non-empty sheaf that is a torsor under constants on non-empty
irreducible opens has a global section. -/
theorem nonempty_sections_of_torsor {C : Type v} [Monoid C]
    [∀ U : Opens X, MulAction C (F.1.obj (op U))]
    (hopen : ∀ Z ∈ irreducibleComponents X, IsOpen Z)
    (hloc : ∀ x : X, ∃ U : Opens X, x ∈ U ∧ Nonempty (F.1.obj (op U)))
    (hres : ∀ (U V : Opens X) (i : V ⟶ U) (c : C) (s : F.1.obj (op U)),
      F.1.map i.op (c • s) = c • F.1.map i.op s)
    (htors : ∀ U : Opens X, IsPreirreducible (U : Set X) → (U : Set X).Nonempty →
      ∀ s : F.1.obj (op U), Function.Bijective fun c : C => c • s) :
    Nonempty (F.1.obj (op (⊤ : Opens X))) :=
  F.nonempty_sections_of_bijective_restriction hopen hloc
    (F.bijective_restriction_of_torsor hres htors)

end TopCat.Sheaf
