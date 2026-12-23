import Canon.Bordism.Higher.BordFrGamma
import Canon.Bordism.Higher.SignedPoint
import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.Bordism.Higher.FramedPointTheory
import Canon.Lemmas.Bordism.Higher.SignedCount
import Canon.Lemmas.HigherCat.ConstDiscreteObj
import Canon.Lemmas.Tangle.Higher.AffineFamily

/-!
# The signed count of framed one-bordisms

The signed number of points of a framed one-dimensional bordism at the middle of its first
interval is constant on path components, and selecting intervals does not change it.  So it is a
map from the spaces of framed one-bordisms to the integers, and objects whose images in a category
of framed one-bordisms are equivalent have the same number.

## Main results

* `HigherBord.PBordFrGamma.signedCount_reindex`: selecting intervals keeps the count.
* `HigherBord.PBordFrGamma.signedCount_eq_of_isEquivalentObj`: equivalent objects of a category of
  framed one-bordisms have equal counts, as have objects joined by an arrow.
-/

open CategoryTheory Opposite Simplicial HigherCat NUpleSimplicialSpace Bundle Filter Topology Set

noncomputable section

universe w

namespace HigherBord

/-- Moving a graph along a map of extended simplices moves its signed points. -/
theorem GraphInf.ncard_signedPoints_preimage {l l' : ℕ} (f : Fin (l + 1) → Fin (l' + 1))
    (G : Set (LineGraph l')) (t : ℝ) (s : ExtSimplex l) (b : Bool) :
    (GraphInf.signedPoints (GraphInf.map f ⁻¹' G) t s b).ncard =
      (GraphInf.signedPoints G t (ExtSimplex.map f s) b).ncard := by
  refine ncard_congr (fun y _ => TotalInf.map f y) ?_ ?_ ?_
  · rintro _ ⟨ht, hs, z, hz, rfl, hsign⟩
    exact ⟨ht, congrArg (ExtSimplex.map f) hs, GraphInf.map f z, hz, rfl, hsign⟩
  · rintro y y' ⟨-, hs, -⟩ ⟨-, hs', -⟩ h
    exact Prod.ext (congrArg Prod.fst h :)
      (Prod.ext (congrArg (fun v : TotalInf 1 l' => v.2.1) h :) (hs.trans hs'.symm))
  · rintro y ⟨ht, hs, z, hz, rfl, hsign⟩
    refine ⟨(z.1.1.1, z.1.1.2.1, s), ⟨ht, rfl, (((z.1.1.1, z.1.1.2.1, s), z.1.2), z.2), ?_, rfl,
      hsign⟩, Prod.ext rfl (Prod.ext rfl hs.symm)⟩
    show GraphInf.map f (((z.1.1.1, z.1.1.2.1, s), z.1.2), z.2) ∈ G
    convert hz using 1
    exact Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl hs.symm)) rfl) rfl

namespace PBordFrGamma

variable {k k' : Fin 1 → ℕ}

/-- The tuples of one framed one-dimensional bordism. -/
abbrev LineTuple (k : Fin 1 → ℕ) (l : ℕ) : Type :=
  StableStrTuple (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1 1
    k l

/-- The middle of the first interval. -/
def middle {l : ℕ} (x : LineTuple k l) (s : ExtSimplex l) : ℝ :=
  ((x.1.1 0).a 0 s + (x.1.1 0).b 0 s) / 2

/-- The middle of the first interval lies inside it. -/
theorem middle_mem {l : ℕ} (x : LineTuple k l) (s : ExtSimplex l) :
    (x.1.1 0).a 0 s < middle x s ∧ middle x s < (x.1.1 0).b 0 s := by
  have h := (x.1.1 0).lt 0 s
  constructor <;> unfold middle <;> linarith

/-- The middle of the first interval depends continuously on the parameter. -/
theorem continuous_middle {l : ℕ} (x : LineTuple k l) : Continuous (middle x) :=
  (((x.1.1 0).smooth_a 0).continuous.add ((x.1.1 0).smooth_b 0).continuous).div_const 2

/-- The signed number of points of a framed one-bordism: the points at the middle of its first
interval at which the framing agrees with the upward direction, minus the others. -/
def signedCount (x : LineTuple k 0) : ℤ :=
  GraphInf.signedCount (x.1.2 0) (middle x (ExtSimplex.vertex 0)) (ExtSimplex.vertex 0)

/-- The count can be taken at any height inside any of the intervals. -/
theorem signedCount_eq_at (x : LineTuple k 0) {j : Fin (k 0 + 1)} {t : ℝ} (s : ExtSimplex 0)
    (ht : (x.1.1 0).a j s < t ∧ t < (x.1.1 0).b j s) :
    signedCount x = GraphInf.signedCount (x.1.2 0) t s := by
  obtain ⟨r, hr⟩ := x.2.1
  obtain ⟨σ, hI, hG⟩ := hr 0
  obtain rfl : s = ExtSimplex.vertex 0 := Subsingleton.elim _ _
  rw [signedCount, ← hG]
  rw [← hI] at ht
  exact σ.signedCount_eq _ (j := 0) (by rw [hI]; exact middle_mem x _) ht

/-- Selecting intervals does not change the count. -/
theorem signedCount_reindex (g : ∀ i : Fin 1, Fin (k' i + 1) →o Fin (k i + 1))
    (x : LineTuple k 0) : signedCount (x.reindex g) = signedCount x := by
  have hmid := middle_mem (x.reindex g) (ExtSimplex.vertex 0)
  rw [signedCount_eq_at x (j := g 0 0) (ExtSimplex.vertex 0) hmid]
  have hset : ∀ b, GraphInf.signedPoints ((x.reindex g).1.2 0)
      (middle (x.reindex g) (ExtSimplex.vertex 0)) (ExtSimplex.vertex 0) b =
      GraphInf.signedPoints (x.1.2 0)
        (middle (x.reindex g) (ExtSimplex.vertex 0)) (ExtSimplex.vertex 0) b := fun b => by
    refine Set.ext fun y => ⟨?_, ?_⟩
    · rintro ⟨ht, hs, z, ⟨hz, -⟩, hzy, hsign⟩
      exact ⟨ht, hs, z, hz, hzy, hsign⟩
    · rintro ⟨ht, hs, z, hz, rfl, hsign⟩
      refine ⟨ht, hs, z, ⟨hz, fun i => ?_⟩, rfl, hsign⟩
      obtain rfl := Fin.fin_one_eq_zero i
      show ((x.1.1 0).reindex (g 0)).a 0 z.1.1.2.2 < z.1.1.2.1 0 ∧
        z.1.1.2.1 0 < ((x.1.1 0).reindex (g 0)).b _ z.1.1.2.2
      rw [ht, hs]
      exact ⟨hmid.1, hmid.2.trans_le (((x.1.1 0).reindex (g 0)).b_mono 0 _ (Fin.zero_le _) _)⟩
  simp only [signedCount, GraphInf.signedCount, hset]

/-- Along a simplex the count of its vertices is constant. -/
theorem signedCount_spatial_eq {l : ℕ} (x : LineTuple k l) (f f' : Fin 1 → Fin (l + 1)) :
    signedCount (x.spatial f) = signedCount (x.spatial f') := by
  have := ExtSimplex.preconnectedSpace l
  obtain ⟨r, hr⟩ := x.2.1
  obtain ⟨σ, hI, hG⟩ := hr 0
  let c : ExtSimplex l → ℤ := fun s => GraphInf.signedCount σ.graphInf (middle x s) s
  have hc : IsLocallyConstant c := by
    refine (IsLocallyConstant.iff_eventually_eq c).2 fun s₀ => ?_
    have h := fun b => σ.eventually_ncard_signedPoints (continuous_middle x) (j := 0)
      (fun s => by rw [hI]; exact middle_mem x s) b s₀
    filter_upwards [h true, h false] with s ht hf
    simp only [c, GraphInf.signedCount, ht, hf]
  have key : ∀ g : Fin 1 → Fin (l + 1),
      signedCount (x.spatial g) = c (ExtSimplex.map g (ExtSimplex.vertex 0)) := fun g => by
    show GraphInf.signedCount (GraphInf.map g ⁻¹' x.1.2 0) _ _ = _
    simp only [GraphInf.signedCount, GraphInf.ncard_signedPoints_preimage, c, hG]
    rfl
  rw [key, key]
  exact hc.apply_eq_of_preconnectedSpace _ _

/-- The count of a vertex of the lifted space of framed one-bordisms at a level. -/
def liftedCount (K : (Fin 1 → SimplexCategory)ᵒᵖ)
    (x : (SSet.uliftFunctor.{w, 0}.obj (((PBordFrGamma 1 1).obj (1 : ℕ)).obj K)).obj (op ⦋0⦌)) :
    ULift.{w} ℤ :=
  ULift.up (signedCount (k := fun i => (K.unop i).len) (ULift.down x))

/-- The two ends of an edge have the same count. -/
theorem liftedCount_eq_of_edge (K : (Fin 1 → SimplexCategory)ᵒᵖ)
    {x y : (SSet.uliftFunctor.{w, 0}.obj (((PBordFrGamma 1 1).obj (1 : ℕ)).obj K)).obj (op ⦋0⦌)}
    (e : SSet.Edge x y) : liftedCount.{w} K x = liftedCount.{w} K y := by
  obtain ⟨⟨p⟩, hsrc, htgt⟩ := e
  subst hsrc htgt
  exact congrArg ULift.up (signedCount_spatial_eq (k := fun i => (K.unop i).len) (l := 1) p _ _)

/-- The count as a map to the integers from the `1`-uple simplicial space of framed
one-bordisms, lifted to any universe. -/
def signedCountTrans :
    (PBordFrGamma 1 1 ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0}).obj (1 : ℕ) ⟶
      (Functor.const _).obj (ULift.{w} ℤ) ⋙ discrete where
  app K := discreteHomEquiv.symm (SSet.π₀.lift (liftedCount.{w} K)
    fun _ _ e => liftedCount_eq_of_edge K e)
  naturality K K' g := by
    apply discreteHomEquiv.injective
    funext c
    induction c with | _ x
    have h : ((Functor.const (Fin 1 → SimplexCategory)ᵒᵖ).obj (ULift.{w} ℤ) ⋙ discrete).map g =
        𝟙 _ := discrete.map_id (ULift.{w} ℤ)
    rw [h, Category.comp_id, discreteHomEquiv_comp, Function.comp_apply, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact congrArg ULift.up (signedCount_reindex (k := fun i => (K.unop i).len)
      (fun i => (g.unop i).toOrderHom) (ULift.down x))

/-- If there is an arrow between the images of two objects in a category of framed one-bordisms,
their counts are equal. -/
theorem signedCount_eq_of_arrow {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1}
    {k : PBordFrGamma 1 1 ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0} ⟶ B}
    (hk : IsFramedBordismCategory k)
    (x y : NUpleSimplicialSpace.Obj ((PBordFrGamma 1 1).obj (1 : ℕ)))
    (u : ((B.obj (1 : ℕ)).homSpace (objMap (k.app (1 : ℕ)) (ULift.up x))
      (objMap (k.app (1 : ℕ)) (ULift.up y))).Obj) :
    signedCount (k := fun _ => 0) x = signedCount (k := fun _ => 0) y := by
  obtain ⟨P, j, i, rfl, hj, hi⟩ := hk
  obtain ⟨c, hc⟩ := exists_factor_of_bijective_mapπ₀ (j.app (1 : ℕ))
    (fun K => (hj (1 : ℕ) K).bijective_mapπ₀) signedCountTrans
  let c' : P.obj (1 : ℕ) ⟶ NUpleSimplicialSpace.const 1 (discrete.obj (ULift.{w} ℤ)) :=
    { app := c.app
      naturality := fun K K' g => c.naturality g }
  obtain ⟨a, -⟩ := (IsWeakEquivalence.bijective_mapπ₀ ((hi (1 : ℕ)).2.2.2
    (objMap (j.app (1 : ℕ)) (ULift.up x)) (objMap (j.app (1 : ℕ)) (ULift.up y)))).2
      (SSet.π₀.mk u)
  obtain ⟨v, -⟩ := SSet.π₀.mk_surjective a
  have h' := eq_of_homSpace_const_discrete
    ((homSpaceMap c' _ _).app (op (zeroIndex 0)) |>.app (op ⦋0⦌) v)
  have hval : ∀ z : NUpleSimplicialSpace.Obj ((PBordFrGamma 1 1).obj (1 : ℕ)),
      objMap c' (objMap (j.app (1 : ℕ)) (ULift.up z)) =
        ULift.up (signedCount (k := fun _ => 0) z) := fun z =>
    (congrArg (fun t => discreteHomEquiv (t.app (op (zeroIndex 1))) (SSet.π₀.mk (ULift.up z)))
      hc).trans (by
        show discreteHomEquiv (signedCountTrans.app _) _ = _
        simp only [signedCountTrans, Equiv.apply_symm_apply]
        rfl)
  rw [hval, hval] at h'
  exact congrArg ULift.down h'

/-- Objects with equivalent images in a category of framed one-bordisms have equal counts. -/
theorem signedCount_eq_of_isEquivalentObj {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1}
    {k : PBordFrGamma 1 1 ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0} ⟶ B}
    (hk : IsFramedBordismCategory k)
    (x y : NUpleSimplicialSpace.Obj ((PBordFrGamma 1 1).obj (1 : ℕ)))
    (h : IsEquivalentObj (B.obj (1 : ℕ)) (objMap (k.app (1 : ℕ)) (ULift.up x))
      (objMap (k.app (1 : ℕ)) (ULift.up y))) :
    signedCount (k := fun _ => 0) x = signedCount (k := fun _ => 0) y := by
  obtain ⟨u, -, -⟩ := h
  obtain ⟨u, rfl⟩ := Quot.exists_rep u
  exact signedCount_eq_of_arrow hk x y u

end PBordFrGamma

end HigherBord
