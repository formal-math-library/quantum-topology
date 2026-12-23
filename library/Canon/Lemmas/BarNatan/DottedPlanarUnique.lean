/-
The operation of a planar arc diagram on dotted cobordisms: uniqueness, the local relations in a
hole, and the cobordisms without dots.
-/
import Canon.Lemmas.BarNatan.CobordismOperation
import Canon.Lemmas.BarNatan.DottedLocal
import Canon.Lemmas.BarNatan.DottedPlanarFunctor
import Canon.Lemmas.BarNatan.OperationLaws
import Canon.Lemmas.BarNatan.PlanarOperation

/-!
# The operation of a planar arc diagram on dotted cobordisms is determined by its values

The operation `BarNatan.ArcDiagram.dotlMap` of a planar arc diagram on the morphisms of the
categories `Cob3Dotl` is `R`-linear in each hole and glues dotted cobordisms.  The classes of
the dotted cobordisms span the modules of morphisms, so these two properties determine it.  The
local relations of dotted cobordisms hold in each hole, whatever the morphisms in the other
holes, and on the cobordisms without dots the operation is the operation
`BarNatan.ArcDiagram.coblMap` on the categories `Cob3l`.

## Main results

* `BarNatan.Cob3Dotl.span_range_homMk`: the classes of the dotted cobordisms span the
  morphisms of `Cob3Dotl R k`.
* `BarNatan.ArcDiagram.eq_dotlMultilinear`, `BarNatan.ArcDiagram.eq_dotlMap_of_update`: a map
  that is `R`-linear in each hole and glues dotted cobordisms is the operation of the diagram.
* `BarNatan.ArcDiagram.dotlMap_update_homMk_sphere`,
  `BarNatan.ArcDiagram.dotlMap_update_homMk_addClosed`,
  `BarNatan.ArcDiagram.dotlMap_update_homMk_two_dots`,
  `BarNatan.ArcDiagram.dotlMap_update_homMk_neck`: the local relations in a hole.
* `BarNatan.ArcDiagram.dotlMap_toDotted_map`: the functors from `Cob³/l` to `Cob³•/l` carry
  the operation on cobordisms to the operation on dotted cobordisms.
-/

open CategoryTheory

namespace BarNatan

variable {k : ℕ} {ι : Type} [Fintype ι] [dec : DecidableEq ι] {ks : ι → ℕ}
variable (R : Type) [CommRing R]

/-- The classes of the dotted cobordisms between two smoothings span the module of the morphisms
of `Cob3Dotl R k` between them. -/
theorem Cob3Dotl.span_range_homMk (O O' : Smoothing k) :
    Submodule.span R (Set.range (Cob3Dotl.homMk R (O := O) (O' := O'))) = ⊤ :=
  top_unique fun f _ => Cob3Dotl.hom_induction R
    (P := fun f => f ∈ Submodule.span R (Set.range (Cob3Dotl.homMk R (O := O) (O' := O'))))
    (Submodule.zero_mem _) (fun C => Submodule.subset_span ⟨C, rfl⟩)
    (fun _ _ hf hg => Submodule.add_mem _ hf hg) (fun r _ hf => Submodule.smul_mem _ r hf) f

omit [Fintype ι] in
/-- Two multilinear maps that agree on the families of elements of sets that span the modules
are equal. -/
theorem multilinearMap_ext_of_span [Finite ι] {A : Type*} [CommRing A] {M : ι → Type*}
    {N : Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)] [AddCommGroup N] [Module A N]
    (m m' : MultilinearMap A M N) (S : ∀ i, Set (M i))
    (hS : ∀ i, Submodule.span A (S i) = ⊤)
    (h : ∀ s : ∀ i, M i, (∀ i, s i ∈ S i) → m s = m' s) : m = m' := by
  ext f
  have key := multilinearMap_mem_of_mem_span (m - m') S ⊥
    (fun s hs => (Submodule.mem_bot A).2 (sub_eq_zero.2 (h s hs))) f
    fun i => (hS i).symm ▸ Submodule.mem_top
  exact sub_eq_zero.1 ((Submodule.mem_bot A).1 key)

namespace ArcDiagram

/-- **The operation of a planar arc diagram on dotted cobordisms is determined by its values on
dotted cobordisms.**  A map of the families of morphisms of the categories `Cob3Dotl` in the
holes that is `R`-linear in each hole and sends every family of classes of dotted cobordisms to
the class of the dotted cobordism glued from them is the operation of the diagram. -/
theorem eq_dotlMultilinear (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {O O' : ∀ i, Smoothing (ks i)}
    (m : MultilinearMap R (fun i => Cob3Dotl.of R (O i) ⟶ Cob3Dotl.of R (O' i))
      (Cob3Dotl.of R (D.smoothing O) ⟶ Cob3Dotl.of R (D.smoothing O')))
    (h : ∀ C : ∀ i, DottedCobordism (O i) (O' i),
      m (fun i => Cob3Dotl.homMk R (C i)) = Cob3Dotl.homMk R (D.dotMap C)) :
    m = D.dotlMultilinear R hD (fun i => Cob3Dotl.of R (O i)) (fun i => Cob3Dotl.of R (O' i)) := by
  refine multilinearMap_ext_of_span m _ (fun i => Set.range (Cob3Dotl.homMk R))
    (fun i => Cob3Dotl.span_range_homMk R (O i) (O' i)) fun s hs => ?_
  choose C hC using hs
  obtain rfl : (fun i => Cob3Dotl.homMk R (C i)) = s := funext hC
  exact (h C).trans (D.dotlMap_homMk R hD C).symm

/-- The same, for a map that is additive and homogeneous in each hole: it is the operation of
the planar arc diagram as soon as it sends every family of classes of dotted cobordisms to the
class of the dotted cobordism glued from them. -/
theorem eq_dotlMap_of_update (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {O O' : ∀ i, Smoothing (ks i)}
    (Φ : (∀ i, Cob3Dotl.of R (O i) ⟶ Cob3Dotl.of R (O' i)) →
      (Cob3Dotl.of R (D.smoothing O) ⟶ Cob3Dotl.of R (D.smoothing O')))
    (hadd : ∀ (f : ∀ i, Cob3Dotl.of R (O i) ⟶ Cob3Dotl.of R (O' i)) (i : ι)
      (g h : Cob3Dotl.of R (O i) ⟶ Cob3Dotl.of R (O' i)),
      Φ (Function.update f i (g + h)) = Φ (Function.update f i g) + Φ (Function.update f i h))
    (hsmul : ∀ (f : ∀ i, Cob3Dotl.of R (O i) ⟶ Cob3Dotl.of R (O' i)) (i : ι) (a : R)
      (g : Cob3Dotl.of R (O i) ⟶ Cob3Dotl.of R (O' i)),
      Φ (Function.update f i (a • g)) = a • Φ (Function.update f i g))
    (h : ∀ C : ∀ i, DottedCobordism (O i) (O' i),
      Φ (fun i => Cob3Dotl.homMk R (C i)) = Cob3Dotl.homMk R (D.dotMap C))
    (f : ∀ i, Cob3Dotl.of R (O i) ⟶ Cob3Dotl.of R (O' i)) : Φ f = D.dotlMap R hD f :=
  congrArg (fun m : MultilinearMap R (fun i => Cob3Dotl.of R (O i) ⟶ Cob3Dotl.of R (O' i))
      (Cob3Dotl.of R (D.smoothing O) ⟶ Cob3Dotl.of R (D.smoothing O')) => m f)
    (D.eq_dotlMultilinear R hD
      { toFun := Φ
        map_update_add' := by
          intro inst f i g h
          cases Subsingleton.elim inst dec
          exact hadd f i g h
        map_update_smul' := by
          intro inst f i a g
          cases Subsingleton.elim inst dec
          exact hsmul f i a g } h)

/-- The operation of a planar arc diagram vanishes on a family of morphisms one of which is
zero. -/
theorem dotlMap_update_zero (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {X Y : ∀ i, Cob3Dotl R (ks i)} (f : ∀ i, X i ⟶ Y i) (i : ι) :
    D.dotlMap R hD (Function.update f i 0) = 0 :=
  (D.dotlMultilinear R hD X Y).map_update_zero f i

/-- **A sphere in a hole**, for the operation on morphisms: a dotted cobordism with a closed
sphere without dots, placed into a hole of a planar arc diagram next to any morphisms in the
other holes, gives zero. -/
theorem dotlMap_update_homMk_sphere (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {O O' : ∀ i, Smoothing (ks i)} (f : ∀ i, Cob3Dotl.of R (O i) ⟶ Cob3Dotl.of R (O' i))
    (i₀ : ι) (C : DottedCobordism (O i₀) (O' i₀)) (h : (0, 0) ∈ C.closed) :
    D.dotlMap R hD (Function.update f i₀ (Cob3Dotl.homMk R C)) = 0 := by
  rw [Cob3Dotl.homMk_eq_zero_of_sphere R C h]
  exact D.dotlMap_update_zero R hD f i₀

/-- **A dotted sphere in a hole**, for the operation on morphisms: a closed sphere with one dot
may be removed from a dotted cobordism in a hole of a planar arc diagram. -/
theorem dotlMap_update_homMk_addClosed (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {O O' : ∀ i, Smoothing (ks i)} (f : ∀ i, Cob3Dotl.of R (O i) ⟶ Cob3Dotl.of R (O' i))
    (i₀ : ι) (C : DottedCobordism (O i₀) (O' i₀)) :
    D.dotlMap R hD (Function.update f i₀ (Cob3Dotl.homMk R (C.addClosed 0 1))) =
      D.dotlMap R hD (Function.update f i₀ (Cob3Dotl.homMk R C)) := by
  rw [Cob3Dotl.homMk_addClosed_zero_one R C]

/-- **Two dots in a hole**, for the operation on morphisms: a dotted cobordism with a
component, closed or not, that carries more than one dot, placed into a hole of a planar arc
diagram next to any morphisms in the other holes, gives zero. -/
theorem dotlMap_update_homMk_two_dots (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {O O' : ∀ i, Smoothing (ks i)} (f : ∀ i, Cob3Dotl.of R (O i) ⟶ Cob3Dotl.of R (O' i))
    (i₀ : ι) (C : DottedCobordism (O i₀) (O' i₀))
    (h : (∃ p, 1 < C.dots p) ∨ ∃ e ∈ C.closed, 1 < e.2) :
    D.dotlMap R hD (Function.update f i₀ (Cob3Dotl.homMk R C)) = 0 := by
  have h0 : Cob3Dotl.homMk R C = 0 := by
    rcases h with ⟨p, hp⟩ | ⟨e, he, h2⟩
    · exact Cob3Dotl.homMk_eq_zero_of_two_le_dots R C p hp
    · exact Cob3Dotl.homMk_eq_zero_of_two_le_closed R C e he h2
  rw [h0]
  exact D.dotlMap_update_zero R hD f i₀

/-- **Neck cutting in a hole**, for the operation on morphisms: a dotted cobordism capped by a
tube on two new loops, placed into a hole of a planar arc diagram next to any morphisms in the
other holes, gives the sum of the values at the dotted cobordism capped by two disks of which
the first, respectively the second, carries a dot. -/
theorem dotlMap_update_homMk_neck (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {O O' : ∀ i, Smoothing (ks i)} (f : ∀ i, Cob3Dotl.of R (O i) ⟶ Cob3Dotl.of R (O' i))
    (i₀ : ι) (E : DottedCobordism ((O i₀).addLoops 2) (O' i₀)) :
    D.dotlMap R hD (Function.update f i₀
        (Cob3Dotl.homMk R ((DottedCobordism.neck (O i₀)).comp E))) =
      D.dotlMap R hD (Function.update f i₀
        (Cob3Dotl.homMk R ((DottedCobordism.caps (O i₀) ![1, 0]).comp E))) +
      D.dotlMap R hD (Function.update f i₀
        (Cob3Dotl.homMk R ((DottedCobordism.caps (O i₀) ![0, 1]).comp E))) := by
  rw [Cob3Dotl.homMk_neck_comp R E]
  exact D.dotlMap_update_add R hD f i₀ _ _

/-- **The operation on dotted cobordisms extends the operation on cobordisms.**  The functors
from `Cob³/l` to `Cob³•/l`, which regard a cobordism as a dotted cobordism without dots, carry
the operation of a planar arc diagram on the morphisms of the categories `Cob3l` to its
operation on the morphisms of the categories `Cob3Dotl`. -/
theorem dotlMap_toDotted_map (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {X Y : ∀ i, Cob3l (ks i)} (f : ∀ i, X i ⟶ Y i) :
    D.dotlMap R hD (fun i => (Cob3l.toDotted R (ks i)).map (f i)) =
      (Cob3l.toDotted R k).map (D.coblMap hD f) := by
  let G : (∀ i, Cob3l (ks i)) ⥤ Cob3Dotl R k :=
    Functor.pi (fun i => Cob3l.toDotted R (ks i)) ⋙ D.dotCobLift R hD
  let G' : (∀ i, Cob3l (ks i)) ⥤ Cob3Dotl R k := D.coblOp hD ⋙ Cob3l.toDotted R k
  have hupd : ∀ (X Y : ∀ i, Cob3l (ks i)) (f : ∀ i, X i ⟶ Y i) (i : ι) (g : X i ⟶ Y i),
      (fun j => (Cob3l.toDotted R (ks j)).map (Function.update f i g j)) =
        Function.update (fun j => (Cob3l.toDotted R (ks j)).map (f j)) i
          ((Cob3l.toDotted R (ks i)).map g) := fun X Y f i g => funext fun j =>
    Function.apply_update (fun j (e : X j ⟶ Y j) => (Cob3l.toDotted R (ks j)).map e) f i g j
  have hG : IsSlotAdditive G := by
    intro X Y f i g h
    change (D.dotCobLift R hD).map
        (fun j => (Cob3l.toDotted R (ks j)).map (Function.update f i (g + h) j)) =
      (D.dotCobLift R hD).map
        (fun j => (Cob3l.toDotted R (ks j)).map (Function.update f i g j)) +
      (D.dotCobLift R hD).map
        (fun j => (Cob3l.toDotted R (ks j)).map (Function.update f i h j))
    rw [hupd, hupd, hupd, Functor.map_add]
    exact isSlotAdditive_multiLiftLin R (fun i => dottedRel R (ks i)) (D.dotCobQuot R hD)
      (D.killsRelLin_dotCobQuot R hD) _ _ _ i _ _
  have hG' : IsSlotAdditive G' := by
    intro X Y f i g h
    change (Cob3l.toDotted R k).map ((D.coblOp hD).map (Function.update f i (g + h) : X ⟶ Y)) =
      (Cob3l.toDotted R k).map ((D.coblOp hD).map (Function.update f i g : X ⟶ Y)) +
      (Cob3l.toDotted R k).map ((D.coblOp hD).map (Function.update f i h : X ⟶ Y))
    rw [D.isSlotAdditive_coblOp hD X Y f i g h, Functor.map_add]
  have key := Cob3l.naturality_of_homMk hG hG' (fun X => 𝟙 (G'.obj X)) (fun P P' C => ?_)
    (X := X) (Y := Y) f
  · exact (D.dotlMap_eq_dotCobLift_map R hD _).trans
      ((Category.comp_id _).symm.trans (key.trans (Category.id_comp _)))
  · refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    have h1 : G.map (X := fun i => Cob3l.of (P i)) (Y := fun i => Cob3l.of (P' i))
        (fun i => Cob3l.homMk (C i)) =
        D.dotlMap R hD (X := fun i => Cob3Dotl.of R (P i)) (Y := fun i => Cob3Dotl.of R (P' i))
          (fun i => Cob3Dotl.homMk R (DottedCobordism.ofCobordism (C i))) :=
      (congrArg ((D.dotCobLift R hD).map (X := fun i => Cob3Dotl.of R (P i))
        (Y := fun i => Cob3Dotl.of R (P' i)))
        (funext fun i => Cob3l.toDotted_map_homMk R (C i))).trans
        (D.dotlMap_eq_dotCobLift_map R hD _).symm
    have h2 : G'.map (X := fun i => Cob3l.of (P i)) (Y := fun i => Cob3l.of (P' i))
        (fun i => Cob3l.homMk (C i)) =
        Cob3Dotl.homMk R (DottedCobordism.ofCobordism (D.map C)) :=
      (congrArg (Cob3l.toDotted R k).map (D.coblOp_map hD C)).trans
        (Cob3l.toDotted_map_homMk R (D.map C))
    rw [h1, h2, D.dotlMap_homMk R hD, D.dotMap_ofCobordism]

end ArcDiagram

end BarNatan
