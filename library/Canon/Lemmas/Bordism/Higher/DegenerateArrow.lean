import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Lemmas.Bordism.Higher.BoxVertex
import Canon.Lemmas.Bordism.Higher.LoopedBord
import Canon.Lemmas.HigherCat.EdgeClass
import Canon.Lemmas.HigherCat.ObjZeroInjective

/-!
# An arrow between coinciding midpoints is degenerate

The intervals of an arrow of the bordisms cut along one direction are ordered, so if their
midpoints coincide then they coincide, the manifold lies in the box of either of them, and the
arrow is the degenerate arrow on its source. Its class is an identity.

## Main results

* `HigherBord.LoopedBord.eq_σ_of_midpoint_eq`: the arrow is degenerate.
* `HigherBord.LoopedBord.exists_eq_eqToHom_of_midpoint_eq`: its class is an identity.
-/

open CategoryTheory Opposite Simplicial HigherCat

noncomputable section

namespace HigherBord

/-- Two ordered intervals with one midpoint are one interval. -/
theorem IntSimplex.eq_of_midpoint_eq {m : ℕ} (I : IntSimplex m 0) (hm : m ≤ 1)
    (h : (I.a 0 (ExtSimplex.vertex 0) + I.b 0 (ExtSimplex.vertex 0)) / 2 =
      (I.a (Fin.last m) (ExtSimplex.vertex 0) + I.b (Fin.last m) (ExtSimplex.vertex 0)) / 2)
    (j : Fin (m + 1)) : I.a j = I.a 0 ∧ I.b j = I.b 0 := by
  have ha := I.a_mono 0 (Fin.last m) (Fin.zero_le _) (ExtSimplex.vertex 0)
  have hb := I.b_mono 0 (Fin.last m) (Fin.zero_le _) (ExtSimplex.vertex 0)
  rcases eq_or_ne j 0 with rfl | hj
  · exact ⟨rfl, rfl⟩
  obtain rfl : j = Fin.last m := Fin.ext (by
    have := j.isLt
    have : (j : ℕ) ≠ 0 := fun e => hj (Fin.ext e)
    simp only [Fin.val_last]
    omega)
  exact ⟨funext fun s => by rw [ExtSimplex.eq_vertex_zero s]; linarith,
    funext fun s => by rw [ExtSimplex.eq_vertex_zero s]; linarith⟩

variable {k : ℕ}

/-- An arrow of the bordisms cut along one direction whose two midpoints coincide is the
degenerate arrow on its source. -/
theorem LoopedBord.eq_σ_of_midpoint_eq (a : ((LoopedBord k 0).zeroSlice _⦋1⦌) _⦋0⦌)
    (h : PBordGamma.midpoint (LoopedBord.arrowCell a) (Fin.addNat 0 0) 0 =
      PBordGamma.midpoint (LoopedBord.arrowCell a) (Fin.addNat 0 0) (Fin.last _)) :
    a = ((LoopedBord k 0).zeroSlice.σ 0).app (op ⦋0⦌) (edgeSource _ a) := by
  let g : (consFunctor 0).obj (⦋1⦌, zeroIndex 0) ⟶ (consFunctor 0).obj (⦋1⦌, zeroIndex 0) :=
    (consFunctor 0).map ((SimplexCategory.σ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0, 𝟙 _) :
      ((⦋1⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶ (⦋1⦌, zeroIndex 0))
  have hg : ((LoopedBord k 0).zeroSlice.σ 0).app (op ⦋0⦌) (edgeSource _ a) =
      (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).map g.op).app (op ⦋0⦌) a :=
    ((congrArg (fun t => t.app (op ⦋0⦌) a) ((LoopedBord k 0).zeroSlice.map_comp
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (SimplexCategory.σ (n := 0) 0).op)).symm)
  let p : (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).obj
      (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))) _⦋0⦌ := a
  have hI : ∀ i : Fin (1 + 0), (PBordGamma.intervals p i).reindex (g i).toOrderHom =
      PBordGamma.intervals p i := fun i => by
    obtain rfl : i = Fin.addNat 0 0 := Subsingleton.elim (α := Fin 1) _ _
    have he := IntSimplex.eq_of_midpoint_eq (PBordGamma.intervals p (Fin.addNat 0 0)) le_rfl h
    exact IntSimplex.ext (funext fun j => (he _).1.trans (he j).1.symm)
      (funext fun j => (he _).2.trans (he j).2.symm)
  rw [hg]
  refine Subtype.ext (Prod.ext (funext fun i => (hI i).symm) (funext fun β => ?_))
  refine (Set.inter_eq_left.2 fun y hy => ?_).symm
  show y.2 ∈ boxFamily fun i => (PBordGamma.intervals p i).reindex (g i).toOrderHom
  rw [funext hI]
  exact PBordGamma.total_subset_box p β y hy

/-- An arrow of the bordisms cut along one direction whose two midpoints coincide begins and
ends at one object, and its class is the identity of that object. -/
theorem LoopedBord.exists_eq_eqToHom_of_midpoint_eq {x x' : (LoopedBord k 0).Obj}
    {a : ((LoopedBord k 0).zeroSlice _⦋1⦌) _⦋0⦌}
    (hs : edgeSource _ a = NUpleSimplicialSpace.objZero _ x)
    (ht : edgeTarget _ a = NUpleSimplicialSpace.objZero _ x')
    (h : PBordGamma.midpoint (LoopedBord.arrowCell a) (Fin.addNat 0 0) 0 =
      PBordGamma.midpoint (LoopedBord.arrowCell a) (Fin.addNat 0 0) (Fin.last _)) :
    ∃ e : x = x', hoCat.homOfEdge a hs ht = eqToHom (congrArg hoCat.mk e) := by
  have ha := LoopedBord.eq_σ_of_midpoint_eq a h
  have hxx : NUpleSimplicialSpace.objZero (LoopedBord k 0) x =
      NUpleSimplicialSpace.objZero (LoopedBord k 0) x' :=
    hs.symm.trans (((congrArg (fun t => edgeTarget _ t) ha).trans
      (mapSpace.edgeTarget_σ _ _)).symm.trans ht)
  obtain rfl : x = x' := objZero_injective _ hxx
  refine ⟨rfl, ?_⟩
  generalize edgeSource _ a = p at ha
  subst ha
  exact hoCat.homOfEdge_σ (X := LoopedBord k 0) x p hs ht

end HigherBord
