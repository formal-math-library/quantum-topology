import Canon.Jacobi.MixedSpace
import Canon.Jacobi.StringLinkAlgebra
import Canon.Lemmas.Jacobi.StackLaws
import Canon.Lemmas.Jacobi.SlideApart

/-!
# The spaces of mixed Jacobi diagrams as modules by connected sum

For a component `x` of the skeleton, the algebra `C(x)` of closed Jacobi diagrams on `x` acts on
the space `C(x_1, …, x_n | y_1, …, y_m)` of mixed Jacobi diagrams by connected sum along `x`: a
diagram of `C(x)` is inserted into the component `x` of a mixed diagram. This makes the space of
mixed diagrams a module over `C(x)`, over any commutative ring of scalars.

## Main definitions

* `Jacobi.TangleDiagram.ofStrand`: a diagram on one strand as a diagram on one site.
* `Jacobi.TangleSpace.strandSum k κ s hs`: the connected sum, along a component `s` of the
  skeleton, of the diagrams on one strand with the diagrams on the sites `S`, as a bilinear map.
* `Jacobi.MixedSpace.connSumModule k closed Y x`: the structure of module over `C(x)` on the space
  of mixed diagrams, by connected sum along the component `x`.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

/-- A diagram on the skeleton of one strand, as a diagram on one site: the same graph, with the
legs of the strand, in their order, as the legs of the site. -/
def ofStrand (D : TangleDiagram (StringLinkStrand 1)) : TangleDiagram Unit where
  V := D.V
  L := D.L
  graph := D.graph
  legs _ := D.legs 0
  legs_nodup _ := D.legs_nodup 0
  legs_disjoint s t hst := absurd (Subsingleton.elim s t) hst
  legs_cover l := by
    obtain ⟨s, hs⟩ := D.legs_cover l
    exact ⟨(), Subsingleton.elim s 0 ▸ hs⟩
  linked_leg := D.linked_leg

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable (k : Type*) [CommRing k] {S : Type} [DecidableEq S] (κ : S → SiteKind)

/-- The linear map that inserts a fixed diagram `D` on one site into the site `s` of the diagrams
on the sites `S`: the class of `E` goes to the class of the diagram whose graph is the disjoint
union of the two graphs and in which the legs of `D`, in their order, stand before the legs of `E`
at `s`. The ring of scalars is any commutative ring. -/
def insertRight (s : S) (D : TangleDiagram Unit) : TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  lift (fun E => of k κ (unionAt s D E))
    (fun _ _ h => of_unionAt_iso_snd s D h)
    (fun E v _ _ hij => of_unionAt_swapSlots_right s D E v hij)
    (fun E _ _ hD hvw => of_unionAt_ihx_right s D E hD hvw)
    (fun E _ _ _ _ _ hpq ht hl => of_unionAt_stu_right s D E hpq ht hl)
    (fun E _ _ ht hℓ => sum_of_unionAt_fuse_snd s D E ht hℓ)

@[simp]
theorem insertRight_of (s : S) (D : TangleDiagram Unit) (E : TangleDiagram S) :
    insertRight k κ s D (of k κ E) = of k κ (unionAt s D E) := by
  rw [insertRight, lift_of]

theorem insertRight_empty (s : S) : insertRight k κ s (empty Unit) = LinearMap.id :=
  hom_ext fun E => by
    rw [insertRight_of, LinearMap.id_apply]
    exact (of_iso (iso_empty_unionAt s E)).symm

theorem insertRight_unionAt (s : S) (D E : TangleDiagram Unit) :
    insertRight k κ s (unionAt () D E) = (insertRight k κ s D).comp (insertRight k κ s E) :=
  hom_ext fun F => by
    rw [LinearMap.comp_apply, insertRight_of, insertRight_of, insertRight_of]
    exact (of_iso (iso_unionAt_assoc s D E F)).symm

/-- The connected sum, along a component `s` of the skeleton, an interval or a circle, of the
diagrams on one strand with the diagrams on the sites `S`: the classes of a diagram `D` on the
strand and of a diagram `E` go to the class of the diagram whose graph is the disjoint union of
the two graphs and in which the legs of `D`, in their order along the strand, are inserted into
the component `s` before the legs of `E`. The ring of scalars is any commutative ring. -/
def strandSum (s : S) (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) :
    TangleSpace k (stringLinkKinds 1) →ₗ[k] TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  lift (fun D => insertRight k κ s D.ofStrand)
    (fun D D' h => hom_ext fun E => by
      obtain ⟨f, g, hg, hl⟩ := h
      have e : D'.legs 0 = (D.legs 0).map g := hl 0
      rw [insertRight_of, insertRight_of]
      exact of_iso (iso_unionAt_left (D := D.ofStrand) (D' := D'.ofStrand) s E f g hg
        (SiteKind.SameLegs.of_eq _
          (congrArg (fun l => l.map Sum.inl ++ (E.legs s).map Sum.inr) e))))
    (fun D v _ _ hij => hom_ext fun E => by
      rw [LinearMap.neg_apply, insertRight_of, insertRight_of]
      exact of_unionAt_swapSlots_left s D.ofStrand E v hij)
    (fun D _ _ hD hvw => hom_ext fun E => by
      rw [LinearMap.add_apply, insertRight_of, insertRight_of, insertRight_of]
      exact of_unionAt_ihx_left s D.ofStrand E hD hvw)
    (fun D t _ _ _ _ hpq _ hl => hom_ext fun E => by
      rw [LinearMap.sub_apply, insertRight_of, insertRight_of, insertRight_of]
      exact of_unionAt_stu_left s D.ofStrand E hpq hs
        ((congrArg D.legs (Subsingleton.elim 0 t)).trans hl))
    (fun _ t _ ht _ => absurd ht (by unfold stringLinkKinds; decide))

theorem strandSum_of (s : S) (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (D : TangleDiagram (StringLinkStrand 1)) :
    strandSum k κ s hs (of k _ D) = insertRight k κ s D.ofStrand := by
  rw [strandSum, lift_of]

/-- The connected sum of the classes of two diagrams is the class of the diagram in which the
first is inserted into the component `s` of the second. -/
theorem strandSum_of_of (s : S) (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (D : TangleDiagram (StringLinkStrand 1)) (E : TangleDiagram S) :
    strandSum k κ s hs (of k _ D) (of k κ E) = of k κ (unionAt s D.ofStrand E) := by
  rw [strandSum_of, insertRight_of]

/-- The class of the diagram without vertices acts as the identity. -/
theorem strandSum_empty (s : S) (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (x : TangleSpace k κ) :
    strandSum k κ s hs (of k _ (empty (StringLinkStrand 1))) x = x := by
  rw [strandSum_of]
  exact LinearMap.congr_fun (insertRight_empty k κ s) x

/-- Acting by a stacking product of two diagrams on the strand is acting by one after the
other. -/
theorem strandSum_stack (s : S) (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (a b : TangleSpace k (stringLinkKinds 1)) (x : TangleSpace k κ) :
    strandSum k κ s hs (stack k (stringLinkKinds 1) (stringLinkKinds_free 1) a b) x
      = strandSum k κ s hs a (strandSum k κ s hs b x) := by
  induction a using induction_on with
  | h0 => simp
  | hof D =>
    induction b using induction_on with
    | h0 => simp
    | hof E =>
      rw [stack_of_of, strandSum_of, strandSum_of, strandSum_of]
      exact LinearMap.congr_fun (insertRight_unionAt k κ s D.ofStrand E.ofStrand) x
    | hadd b b' hb hb' => simp only [map_add, LinearMap.add_apply, hb, hb']
    | hsmul r b hb => simp only [map_smul, LinearMap.smul_apply, hb]
  | hadd a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

end TangleSpace

namespace MixedSpace

open TangleSpace

/-- A component of the skeleton of a space of mixed diagrams is an interval or a circle. -/
theorem mixedKinds_component {X : Type} (closed : X → Bool) (Y : Type) (x : X) :
    mixedKinds closed Y (Sum.inl x) = SiteKind.interval ∨
      mixedKinds closed Y (Sum.inl x) = SiteKind.circle := by
  cases h : closed x <;> simp [mixedKinds, h]

/-- The structure of module over the algebra `C(x)` on the space `C(x_1, …, x_n | y_1, …, y_m)`
of mixed Jacobi diagrams, by **connected sum along the component `x`** of the skeleton, written
`#`. The algebra `C(x)` is the algebra of closed Jacobi diagrams on one interval with its stacking
product, `Jacobi.stringLinkAlgebra k 1`. The class of a diagram `D` of `C(x)` acts on the class of
a mixed diagram `E` by inserting `D` into the component `x` of `E`: `D # E` is the class of the
diagram whose graph is the disjoint union of the two graphs and in which the legs of `D`, in
their order, stand on `x` before the legs of `E`; the action is extended bilinearly. It is well
defined on the classes modulo the STU, IHX, antisymmetry and link relations, and it does not
depend on the place of `x` where `D` is inserted nor, when `x` is a circle, on the point where
the circle is cut. A product acts as the composition, `(D · D') # E = D # (D' # E)`, and the
diagram without vertices acts as the identity. With one component `x` and one label `y` this is
the `C(x)`-module `C(x | y)`; without labels it is the action `#` of `C(x)` on the space `C(X)`
of closed diagrams on the skeleton.

See more: cdm-vassiliev-book p.159
See more: cdm-vassiliev-book p.160
See more: cdm-vassiliev-book p.159

Convention: `C(x)` is the algebra of diagrams on one interval, also when `x` is a circle; `D` is inserted at the start of `x`, before the legs of `E` (the class is the same at any other place of `x`); a left module, the right action being equal to it; any commutative ring; spaces not completed. -/
abbrev connSumModule (k : Type*) [CommRing k] {X : Type} [DecidableEq X] (closed : X → Bool)
    (Y : Type) [DecidableEq Y] (x : X) :
    Module (stringLinkAlgebra k 1) (MixedSpace k closed Y) where
  smul a v := strandSum k (mixedKinds closed Y) (Sum.inl x) (mixedKinds_component closed Y x) a v
  one_smul v := strandSum_empty k (mixedKinds closed Y) (Sum.inl x) _ v
  mul_smul a b v := strandSum_stack k (mixedKinds closed Y) (Sum.inl x) _ a b v
  smul_zero _ := map_zero _
  smul_add _ v w := map_add _ v w
  add_smul a b v := LinearMap.map_add₂ _ a b v
  zero_smul v := LinearMap.map_zero₂ _ v

end MixedSpace

end Jacobi

end
