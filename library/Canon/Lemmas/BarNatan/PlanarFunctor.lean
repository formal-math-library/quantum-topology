/-
The functor of a planar arc diagram on the cobordism categories and its multilinear extension.
-/
import Canon.BarNatan.PlanarComposition
import Canon.Lemmas.BarNatan.Cob3Relations
import Canon.Lemmas.BarNatan.PlanarCrossingless
import Canon.Lemmas.BarNatan.PlanarFourTu
import Canon.Lemmas.BarNatan.PlanarMapId
import Canon.Lemmas.BarNatan.PlanarRelations

/-!
# The functor of a planar arc diagram on cobordisms

A planar arc diagram `D` acts on smoothings, by placing them into its holes, and on cobordisms, by
placing them into the cylinders over its holes.  These two operations form a functor from the
product of the categories `Cob3 (ks i)` to `Cob3 k`, which respects the local relations `S`, `T`
and `4Tu` in each hole.  Its multilinear extension is therefore a functor on the product of the
categories `Cob3l (ks i)`, and the classes of the combinations glued from formal combinations of
cobordisms depend only on the classes of these: this is what defines the operation
`BarNatan.ArcDiagram.coblMap` of the diagram on morphisms.

## Main definitions

* `BarNatan.ArcDiagram.cob`: the functor `(∀ i, Cob3 (ks i)) ⥤ Cob3 k` of a planar arc diagram.
* `BarNatan.ArcDiagram.cobLift`: its multilinear extension `(∀ i, Cob3l (ks i)) ⥤ Cob3l k`.

## Main results

* `BarNatan.ArcDiagram.killsRel_cobQuot`: the operation on cobordisms respects the local
  relations.
* `BarNatan.ArcDiagram.mapClass_single`: the combination glued from single cobordisms.
* `BarNatan.ArcDiagram.mapClass_eq_cobLift_map`: the class of the combination glued from formal
  combinations of cobordisms is the value of the multilinear extension at their classes.
* `BarNatan.ArcDiagram.mapClass_congr`: the gluing of formal combinations of cobordisms respects
  the local relations, hole by hole.
* `BarNatan.ArcDiagram.exists_mapClass_eq`: the gluing of formal combinations of cobordisms is
  well defined on classes.
-/

open CategoryTheory

namespace BarNatan

/-- A multilinear map on families of finitely supported integer functions is the sum of its
values at the families of points, multiplied by the products of the coefficients. -/
theorem multilinearMap_apply_eq_sum {ι : Type} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    {M : Type*} [AddCommGroup M] (m : MultilinearMap ℤ (fun i => κ i →₀ ℤ) M)
    (a : ∀ i, κ i →₀ ℤ) :
    m a = ∑ c ∈ Fintype.piFinset fun i => (a i).support,
      (∏ i, a i (c i)) • m (fun i => Finsupp.single (c i) 1) := by
  have h : a = fun i => ∑ j ∈ (a i).support, a i j • Finsupp.single j (1 : ℤ) := by
    funext i
    conv_lhs => rw [← Finsupp.sum_single (a i)]
    simp only [Finsupp.sum, Finsupp.smul_single_one]
  conv_lhs => rw [h]
  rw [MultilinearMap.map_sum_finset]
  exact Finset.sum_congr rfl fun c _ =>
    m.map_smul_univ (fun i => a i (c i)) (fun i => Finsupp.single (c i) 1)

namespace ArcDiagram

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}

/-- The operation of a planar arc diagram `D` on the cobordism categories: the functor that sends
a family of smoothings to the smoothing obtained by placing them into the holes of `D`, and a
family of cobordisms to the cobordism obtained by placing them into the cylinders over the holes
of `D`. -/
def cob (D : ArcDiagram ι ks k) (hD : D.IsDrawable) : (∀ i, Cob3 (ks i)) ⥤ Cob3 k where
  obj X := Cob3.of (D.smoothing fun i => Cob3.smoothing (X i))
  map f := Cob3.homMk (D.map fun i => Cob3.cob (f i))
  map_id _ := D.map_id (hD.smoothing_pair _)
  map_comp {X _ _} f g :=
    (hD.exists_isCheckerboard fun i => (Cob3.smoothing (X i)).even).elim fun t ht =>
      D.map_comp t ht (hD.smoothing_pair _) (hD.smoothing_pair _) (hD.smoothing_pair _)
        (fun i => Cob3.cob (f i)) (fun i => Cob3.cob (g i))

/-- The operation of a planar arc diagram `D` on the cobordism categories, followed by the
passage from cobordisms to their classes in `Cob3l k`. -/
noncomputable def cobQuot (D : ArcDiagram ι ks k) (hD : D.IsDrawable) :
    (∀ i, Cob3 (ks i)) ⥤ Cob3l k :=
  D.cob hD ⋙ Free.embedding ℤ (Cob3 k) ⋙ CategoryTheory.Quotient.functor (localRel k)

/-- The value of `cobQuot` at a family of cobordisms one of which is replaced. -/
theorem cobQuot_map_update (D : ArcDiagram ι ks k) (hD : D.IsDrawable) (i₀ : ι)
    {X Y : ∀ i, Cob3 (ks i)} (c : ∀ i, X i ⟶ Y i)
    (C : Cobordism (Cob3.smoothing (X i₀)) (Cob3.smoothing (Y i₀))) :
    (D.cobQuot hD).map (Function.update c i₀ (Cob3.homMk C) : X ⟶ Y) =
      Cob3l.homMk (D.map (Function.update (fun i => Cob3.cob (c i)) i₀ C)) :=
  congrArg (fun F => Cob3l.homMk (D.map F)) (funext fun i =>
    Function.apply_update (fun i (e : X i ⟶ Y i) => Cob3.cob e) c i₀ (Cob3.homMk C) i)

/-- The multilinear extension of `cobQuot` at a cobordism placed in one hole. -/
theorem slotSum_cobQuot_freeMk (D : ArcDiagram ι ks k) (hD : D.IsDrawable) (i₀ : ι)
    {X Y : ∀ i, Cob3 (ks i)} (c : ∀ i, X i ⟶ Y i)
    (C : Cobordism (Cob3.smoothing (X i₀)) (Cob3.smoothing (Y i₀))) :
    slotSum (D.cobQuot hD) i₀ c (Cob3.freeMk C) =
      Cob3l.homMk (D.map (Function.update (fun i => Cob3.cob (c i)) i₀ C)) :=
  (slotSum_map (D.cobQuot hD) i₀ c (Cob3.homMk C)).trans (D.cobQuot_map_update hD i₀ c C)

/-- The operation of a planar arc diagram on cobordisms respects the local relations `S`, `T`
and `4Tu` in each hole: a formal combination of cobordisms that these relations set to zero,
placed into one hole next to cobordisms in the other holes, gives zero in `Cob3l k`. -/
theorem killsRel_cobQuot (D : ArcDiagram ι ks k) (hD : D.IsDrawable) :
    KillsRel (fun i => localRel (ks i)) (D.cobQuot hD) := by
  refine killsRel_of_gen _ (fun i => localGenOn (ks i))
    (fun i => localRel_iff_idealRel (ks i)) _ fun i₀ X Y c x hx => ?_
  rcases hx with ⟨C, h0, rfl⟩ | ⟨C, rfl⟩ | ⟨E, rfl⟩
  · refine (D.slotSum_cobQuot_freeMk hD i₀ c C).trans (Cob3l.homMk_eq_zero_of_sphere _ ?_)
    refine D.zero_mem_closed_map _ i₀ ?_
    exact (congrArg (fun e : Cobordism (Cob3.smoothing (X i₀)) (Cob3.smoothing (Y i₀)) =>
      0 ∈ e.closed) (Function.update_self i₀ C fun i => Cob3.cob (c i))).mpr h0
  · have hA := D.slotSum_cobQuot_freeMk hD i₀ c (C.addClosed 1)
    have hB := D.slotSum_cobQuot_freeMk hD i₀ c C
    refine (slotSum_sub (D.cobQuot hD) i₀ c _ _).trans ((congrArg₂ (· - ·) hA
      ((slotSum_add (D.cobQuot hD) i₀ c _ _).trans (congrArg₂ (· + ·) hB hB))).trans ?_)
    exact sub_eq_zero.2 ((congrArg Cob3l.homMk
      (D.map_update_addClosed (fun i => Cob3.cob (c i)) i₀ C 1)).trans
      (Cob3l.homMk_addClosed_one _))
  · obtain ⟨t, ht⟩ := hD.exists_isCheckerboard fun i => (Cob3.smoothing (X i)).even
    refine (slotSum_list_sum (D.cobQuot hD) i₀ c fourTuTerms (fun s => s.1) _).trans ?_
    refine Eq.trans ?_ (D.sum_fourTu_map t ht (fun P q => hD.smoothing_pair P q)
      i₀ (fun i => Cob3.cob (c i)) E)
    exact congrArg List.sum (List.map_congr_left fun s _ =>
      congrArg (fun m => s.1 • m) (D.slotSum_cobQuot_freeMk hD i₀ c _))

/-- The multilinear extension of the functor of a planar arc diagram `D` on cobordisms: the
functor from the product of the categories `Cob3l (ks i)` of the holes of `D` to `Cob3l k` that
sends a family of classes of formal combinations of cobordisms to the class obtained by placing
them into the cylinders over the holes of `D`, additively in each hole. -/
noncomputable def cobLift (D : ArcDiagram ι ks k) (hD : D.IsDrawable) :
    (∀ i, Cob3l (ks i)) ⥤ Cob3l k :=
  multiLift (fun i => localRel (ks i)) (D.cobQuot hD) (D.killsRel_cobQuot hD)

/-- The combination glued from single cobordisms, one in every hole, is the cobordism glued from
them. -/
theorem mapClass_single (D : ArcDiagram ι ks k) {O O' : ∀ i, Smoothing (ks i)}
    (C : ∀ i, Cobordism (O i) (O' i)) :
    D.mapClass (fun i => Finsupp.single (C i) 1) = Cob3l.homMk (D.map C) := by
  unfold mapClass
  have h : (Fintype.piFinset fun i => (Finsupp.single (C i) (1 : ℤ)).support) = {C} := by
    rw [show (fun i => (Finsupp.single (C i) (1 : ℤ)).support) = fun i => {C i} from
      funext fun i => Finsupp.support_single (C i) one_ne_zero]
    exact Fintype.piFinset_singleton C
  rw [h, Finset.sum_singleton]
  simp

/-- The class of the combination glued from formal combinations of cobordisms is the value of
the multilinear extension of the functor on cobordisms at their classes: it depends on the
classes only. -/
theorem mapClass_eq_cobLift_map (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {X Y : ∀ i, Cob3l (ks i)} (x : ∀ i, Cobordism (X i).smoothing (Y i).smoothing →₀ ℤ) :
    D.mapClass x = (D.cobLift hD).map (X := X) (Y := Y)
      (fun i => (CategoryTheory.Quotient.functor (localRel (ks i))).map
        (X := (X i).as) (Y := (Y i).as) (x i)) :=
  ((Finset.sum_congr rfl fun c _ => congrArg (fun m => (∏ i, x i (c i)) • m)
      (multiExtAux_single (D.cobQuot hD) (fun i => (X i).as) (fun i => (Y i).as) c).symm).trans
    (multilinearMap_apply_eq_sum (multiExtAux (D.cobQuot hD) (fun i => (X i).as)
      (fun i => (Y i).as)) x).symm).trans
    (multiLift_map_functor_map (fun i => localRel (ks i)) (D.cobQuot hD) (D.killsRel_cobQuot hD)
      (fun i => (X i).as) (fun i => (Y i).as) x).symm

/-- **The gluing of formal combinations of cobordisms in a planar arc diagram is well defined on
classes.**  For morphisms `f i` of the categories `Cob3l` of the holes, all families of formal
combinations of cobordisms whose classes are the `f i` are glued to combinations with one and the
same class: the value at the `f i` of the multilinear extension of the functor on cobordisms. -/
theorem exists_mapClass_eq (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {X Y : ∀ i, Cob3l (ks i)} (f : ∀ i, X i ⟶ Y i) :
    ∃ g : Cob3l.of (D.smoothing fun i => (X i).smoothing) ⟶
        Cob3l.of (D.smoothing fun i => (Y i).smoothing),
      ∀ x : ∀ i, Cobordism (X i).smoothing (Y i).smoothing →₀ ℤ,
        (∀ i, (CategoryTheory.Quotient.functor (localRel (ks i))).map
          (X := (X i).as) (Y := (Y i).as) (x i) = f i) → D.mapClass x = g :=
  ⟨(D.cobLift hD).map (X := X) (Y := Y) f, fun x hx =>
    (D.mapClass_eq_cobLift_map hD x).trans
      (congrArg ((D.cobLift hD).map (X := X) (Y := Y)) (funext hx))⟩

/-- **The gluing of formal combinations of cobordisms in a planar arc diagram respects the local
relations.**  Two families of formal combinations of cobordisms that are related, hole by hole,
by the local relations and their composites are glued to combinations with the same class. -/
theorem mapClass_congr (D : ArcDiagram ι ks k) (hD : D.IsDrawable) {X Y : ∀ i, Cob3l (ks i)}
    (x y : ∀ i, (X i).as ⟶ (Y i).as)
    (h : ∀ i, HomRel.CompClosure (localRel (ks i)) (x i) (y i)) :
    D.mapClass x = D.mapClass y :=
  (D.mapClass_eq_cobLift_map hD (X := X) (Y := Y) x).trans
    ((congrArg ((D.cobLift hD).map (X := X) (Y := Y)) (funext fun i => Quot.sound (h i))).trans
      (D.mapClass_eq_cobLift_map hD (X := X) (Y := Y) y).symm)

end ArcDiagram

end BarNatan
