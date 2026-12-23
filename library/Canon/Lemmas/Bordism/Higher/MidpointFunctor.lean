import Canon.Bordism.Higher.Comparison
import Canon.Lemmas.Bordism.Higher.EmbeddedCopies
import Canon.Lemmas.Bordism.Higher.MidpointTrack
import Canon.Lemmas.HigherCat.EdgeFunctor

/-!
# The functor that reads off midpoint fibres exists

The bordisms cut along one direction have values in the category of closed manifolds and classes of
bordisms: an object has the fibre over the midpoint of its interval, a path of objects the
diffeomorphism of fibres along it, and an arrow the slab between its two midpoints. They give a
functor on the homotopy category.

## Main results

* `HigherBord.isMidpointFibreFunctor_edgeValues`: the functor of these values sends objects to their
  fibres and arrows to their slabs.
-/

open Set Function CategoryTheory Opposite Simplicial HigherCat
open scoped Manifold ContDiff

namespace HigherBord

open Unoriented.BordismB (ClosedManifold)

variable {k l m : ℕ}

namespace OneBord

/-- A simplex of a space of chains of arrows, as a family of bordisms with intervals. -/
abbrev tuple (p : ((OneBord k).zeroSlice _⦋m⦌) _⦋l⦌) :
    StablePBordTuple (1 + k) 1 1 (fun i => ((consFunctor 0).obj (⦋m⦌, zeroIndex 0) i).len) l :=
  p

/-- The fibre of an object over the midpoint of its interval, as an abstract closed manifold. -/
noncomputable def fibre (x : ((OneBord k).zeroSlice _⦋0⦌) _⦋0⦌) : ClosedManifold k :=
  ((tuple x).exists_isStablyPlaced 0 (ExtSimplex.vertex 0)).choose

/-- The embedding of the fibre of an object. -/
noncomputable def fibreMap (x : ((OneBord k).zeroSlice _⦋0⦌) _⦋0⦌) : (fibre x).carrier → ℕ → ℝ :=
  ((tuple x).exists_isStablyPlaced 0 (ExtSimplex.vertex 0)).choose_spec.choose

/-- The fibre of an object is embedded. -/
theorem isStablyPlaced_fibreMap (x : ((OneBord k).zeroSlice _⦋0⦌) _⦋0⦌) :
    IsStablyPlaced ((tuple x).midFibre 0 (ExtSimplex.vertex 0)) (fibreMap x) :=
  ((tuple x).exists_isStablyPlaced 0 (ExtSimplex.vertex 0)).choose_spec.choose_spec

/-- The ends of a path of objects are its fibres over the two vertices. -/
theorem midFibre_δ (p : ((OneBord k).zeroSlice _⦋0⦌) _⦋1⦌) (i : Fin 2) :
    (tuple (((OneBord k).zeroSlice _⦋0⦌).δ i p)).midFibre 0 (ExtSimplex.vertex 0) =
      (tuple p).midFibre 0 (ExtSimplex.vertex (i.succAbove 0)) := by
  refine ((tuple p).midFibre_spatial (SimplexCategory.δ i).toOrderHom 0 _).trans ?_
  rw [ExtSimplex.map_vertex]
  rfl

/-- The source of an arrow has its fibre over the midpoint of its first interval. -/
theorem isStablyPlaced_source {a : ((OneBord k).zeroSlice _⦋1⦌) _⦋0⦌}
    {x : ((OneBord k).zeroSlice _⦋0⦌) _⦋0⦌} (hx : edgeSource _ a = x) :
    IsStablyPlaced ((tuple a).midFibre 0 (ExtSimplex.vertex 0)) (fibreMap x) := by
  subst hx
  exact (tuple a).midFibre_reindex
    (fun i => (((consFunctor 0).map (show (⦋0⦌, zeroIndex 0) ⟶ (⦋1⦌, zeroIndex 0) from
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0, 𝟙 _))) i).toOrderHom) 0 _ ▸ isStablyPlaced_fibreMap _

/-- The target of an arrow has its fibre over the midpoint of its last interval. -/
theorem isStablyPlaced_target {a : ((OneBord k).zeroSlice _⦋1⦌) _⦋0⦌}
    {x : ((OneBord k).zeroSlice _⦋0⦌) _⦋0⦌} (hx : edgeTarget _ a = x) :
    IsStablyPlaced ((tuple a).midFibre (Fin.last _) (ExtSimplex.vertex 0)) (fibreMap x) := by
  subst hx
  exact (tuple a).midFibre_reindex
    (fun i => (((consFunctor 0).map (show (⦋0⦌, zeroIndex 0) ⟶ (⦋1⦌, zeroIndex 0) from
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1, 𝟙 _))) i).toOrderHom) 0 _ ▸ isStablyPlaced_fibreMap _

/-- The value of a path of objects. -/
theorem exists_path {x y : ((OneBord k).zeroSlice _⦋0⦌) _⦋0⦌}
    {p : ((OneBord k).zeroSlice _⦋0⦌) _⦋1⦌}
    (hx : ((OneBord k).zeroSlice _⦋0⦌).δ 1 p = x) (hy : ((OneBord k).zeroSlice _⦋0⦌).δ 0 p = y) :
    ∃ f : fibre x ⟶ fibre y, IsStableSlab ((tuple p).midPath 0 (ExtSimplex.vertex 0)
      (ExtSimplex.vertex 1)) (fibreMap x) (fibreMap y) f ∧ IsIso f := by
  refine (tuple p).exists_midPath 0 _ _ ?_ ?_
  · subst hx
    exact midFibre_δ p 1 ▸ isStablyPlaced_fibreMap _
  · subst hy
    exact midFibre_δ p 0 ▸ isStablyPlaced_fibreMap _

/-- The value of an arrow. -/
theorem exists_arrow {x y : ((OneBord k).zeroSlice _⦋0⦌) _⦋0⦌}
    {a : ((OneBord k).zeroSlice _⦋1⦌) _⦋0⦌} (hx : edgeSource _ a = x) (hy : edgeTarget _ a = y) :
    ∃ f : fibre x ⟶ fibre y, IsStableSlab ((tuple a).midSlab 0 (Fin.last _) (ExtSimplex.vertex 0))
      (fibreMap x) (fibreMap y) f :=
  (tuple a).exists_midSlab 0 _ _ (isStablyPlaced_source hx) (isStablyPlaced_target hy)

/-- The sides of a triangle of objects. -/
theorem midPath_δ (t : ((OneBord k).zeroSlice _⦋0⦌) _⦋2⦌) (i : Fin 3) :
    (tuple (((OneBord k).zeroSlice _⦋0⦌).δ i t)).midPath 0 (ExtSimplex.vertex 0)
      (ExtSimplex.vertex 1) = (tuple t).midPath 0 (ExtSimplex.vertex (i.succAbove 0))
        (ExtSimplex.vertex (i.succAbove 1)) := by
  refine ((tuple t).midPath_spatial (SimplexCategory.δ i).toOrderHom 0 _ _).trans ?_
  rw [ExtSimplex.map_vertex, ExtSimplex.map_vertex]
  rfl

/-- The corners of a triangle of objects. -/
theorem midFibre_δ_δ (t : ((OneBord k).zeroSlice _⦋0⦌) _⦋2⦌) (i : Fin 3) (j : Fin 2) :
    (tuple (((OneBord k).zeroSlice _⦋0⦌).δ j (((OneBord k).zeroSlice _⦋0⦌).δ i t))).midFibre 0
      (ExtSimplex.vertex 0) = (tuple t).midFibre 0 (ExtSimplex.vertex (i.succAbove
        (j.succAbove 0))) := by
  refine (midFibre_δ _ j).trans
    (((tuple t).midFibre_spatial (SimplexCategory.δ i).toOrderHom 0 _).trans ?_)
  rw [ExtSimplex.map_vertex]
  rfl

/-- The arrows at the ends of a path of arrows. -/
theorem midSlab_δ (A : ((OneBord k).zeroSlice _⦋1⦌) _⦋1⦌) (i : Fin 2) :
    (tuple (((OneBord k).zeroSlice _⦋1⦌).δ i A)).midSlab 0 (Fin.last _) (ExtSimplex.vertex 0) =
      (tuple A).midSlab 0 (Fin.last _) (ExtSimplex.vertex (i.succAbove 0)) := by
  refine ((tuple A).midSlab_spatial (SimplexCategory.δ i).toOrderHom 0 _ _).trans ?_
  rw [ExtSimplex.map_vertex]
  rfl

/-- The fibres at the ends of a path of arrows. -/
theorem midFibre_arrow_δ (A : ((OneBord k).zeroSlice _⦋1⦌) _⦋1⦌) (i : Fin 2) (j : Fin 2) :
    (tuple (((OneBord k).zeroSlice _⦋1⦌).δ i A)).midFibre j (ExtSimplex.vertex 0) =
      (tuple A).midFibre j (ExtSimplex.vertex (i.succAbove 0)) := by
  refine ((tuple A).midFibre_spatial (SimplexCategory.δ i).toOrderHom j _).trans ?_
  rw [ExtSimplex.map_vertex]
  rfl

/-- The paths of objects along the ends of a path of arrows. -/
theorem midPath_arrow_δ (A : ((OneBord k).zeroSlice _⦋1⦌) _⦋1⦌) (i : Fin 2) :
    (tuple (((OneBord k).zeroSlice.δ i).app (op ⦋1⦌) A)).midPath 0 (ExtSimplex.vertex 0)
      (ExtSimplex.vertex 1) = (tuple A).midPath (i.succAbove 0) (ExtSimplex.vertex 0)
        (ExtSimplex.vertex 1) :=
  (tuple A).midPath_reindex
    (fun j => (((consFunctor 0).map (show (⦋0⦌, zeroIndex 0) ⟶ (⦋1⦌, zeroIndex 0) from
      (SimplexCategory.δ i, 𝟙 _))) j).toOrderHom) 0 _ _

/-- The degenerate arrow of an object has a slab without height. -/
theorem midSlab_σ (x : ((OneBord k).zeroSlice _⦋0⦌) _⦋0⦌) {f : fibre x ⟶ fibre x}
    (hf : IsStableSlab ((tuple (((OneBord k).zeroSlice.σ 0).app (op ⦋0⦌) x)).midSlab 0 (Fin.last _)
      (ExtSimplex.vertex 0)) (fibreMap x) (fibreMap x) f) : f = 𝟙 _ :=
  (((tuple x).isStableSlab_midSlab_reindex
    (fun j => (((consFunctor 0).map (show (⦋1⦌, zeroIndex 0) ⟶ (⦋0⦌, zeroIndex 0) from
      (SimplexCategory.σ 0, 𝟙 _))) j).toOrderHom) 0 (Fin.last _) _).1 hf).unique
        ((tuple x).midSlab_self 0 _ (isStablyPlaced_fibreMap x))

/-- The slabs of the sides of a composition witness. -/
theorem isStableSlab_midSlab_δ (t : ((OneBord k).zeroSlice _⦋2⦌) _⦋0⦌) (i : Fin 3)
    {M N : ClosedManifold k} {a : M.carrier → ℕ → ℝ} {b : N.carrier → ℕ → ℝ} {f : M ⟶ N} :
    IsStableSlab ((tuple (((OneBord k).zeroSlice.δ i).app (op ⦋0⦌) t)).midSlab 0 (Fin.last _)
      (ExtSimplex.vertex 0)) a b f ↔ IsStableSlab ((tuple t).midSlab (i.succAbove 0)
        (i.succAbove 1) (ExtSimplex.vertex 0)) a b f :=
  (tuple t).isStableSlab_midSlab_reindex
    (fun j => (((consFunctor 0).map (show (⦋1⦌, zeroIndex 0) ⟶ (⦋2⦌, zeroIndex 0) from
      (SimplexCategory.δ i, 𝟙 _))) j).toOrderHom) 0 (Fin.last _) _

/-- The fibres of the sides of a composition witness. -/
theorem midFibre_comp_δ (t : ((OneBord k).zeroSlice _⦋2⦌) _⦋0⦌) (i : Fin 3) (j : Fin 2) :
    (tuple (((OneBord k).zeroSlice.δ i).app (op ⦋0⦌) t)).midFibre j (ExtSimplex.vertex 0) =
      (tuple t).midFibre (i.succAbove j) (ExtSimplex.vertex 0) :=
  (tuple t).midFibre_reindex
    (fun j => (((consFunctor 0).map (show (⦋1⦌, zeroIndex 0) ⟶ (⦋2⦌, zeroIndex 0) from
      (SimplexCategory.δ i, 𝟙 _))) j).toOrderHom) j _

/-- The values of the bordisms cut along one direction: fibres, and the classes of tracks of fibres
and of slabs. -/
noncomputable def edgeValues (k : ℕ) : EdgeValues (OneBord k).zeroSlice (ClosedManifold k) where
  obj := fibre
  path _ _ _ hx hy := (exists_path hx hy).choose
  isIso_path _ _ _ hx hy := (exists_path hx hy).choose_spec.2
  arrow _ _ _ hx hy := (exists_arrow hx hy).choose
  path_triangle x y z t hx hy hy' hz hx' hz' := by
    have h1 := (exists_path hx hy).choose_spec.1
    have h2 := (exists_path hy' hz).choose_spec.1
    have h3 := (exists_path hx' hz').choose_spec.1
    generalize (exists_path hx hy).choose = f₁ at h1 ⊢
    generalize (exists_path hy' hz).choose = f₂ at h2 ⊢
    generalize (exists_path hx' hz').choose = f₃ at h3 ⊢
    rw [midPath_δ] at h1 h2 h3
    refine (tuple t).midPath_comp 0 (ExtSimplex.vertex 0) (ExtSimplex.vertex 1)
      (ExtSimplex.vertex 2) ?_ ?_ ?_ h1 h2 h3
    · rw [← hx]
      exact midFibre_δ_δ t 2 1 ▸ isStablyPlaced_fibreMap _
    · rw [← hy]
      exact midFibre_δ_δ t 2 0 ▸ isStablyPlaced_fibreMap _
    · rw [← hz]
      exact midFibre_δ_δ t 0 0 ▸ isStablyPlaced_fibreMap _
  arrow_path x y x' y' A hx hy hx' hy' hs hs' ht ht' := by
    have h1 := (exists_arrow hx hy).choose_spec
    have h2 := (exists_path ht ht').choose_spec.1
    have h3 := (exists_path hs hs').choose_spec.1
    have h4 := (exists_arrow hx' hy').choose_spec
    generalize (exists_arrow hx hy).choose = f₁ at h1 ⊢
    generalize (exists_path ht ht').choose = f₂ at h2 ⊢
    generalize (exists_path hs hs').choose = f₃ at h3 ⊢
    generalize (exists_arrow hx' hy').choose = f₄ at h4 ⊢
    rw [midSlab_δ] at h1 h4
    rw [midPath_arrow_δ] at h2 h3
    exact (tuple A).midSlab_midPath 0 (Fin.last _) (ExtSimplex.vertex 0) (ExtSimplex.vertex 1)
      (midFibre_arrow_δ A 1 0 ▸ isStablyPlaced_source hx)
      (midFibre_arrow_δ A 1 1 ▸ isStablyPlaced_target hy)
      (midFibre_arrow_δ A 0 0 ▸ isStablyPlaced_source hx')
      (midFibre_arrow_δ A 0 1 ▸ isStablyPlaced_target hy') h1 h2 h3 h4
  arrow_degenerate x h h' := midSlab_σ x (exists_arrow h h').choose_spec
  arrow_comp x y z t hx hy hy' hz hx' hz' :=
    ((tuple t).midSlab_comp (i := 0) (j := (1 : Fin 3)) (m := (2 : Fin 3)) (by decide) (by decide) _
      (midFibre_comp_δ t 2 0 ▸ isStablyPlaced_source hx)
      (midFibre_comp_δ t 2 1 ▸ isStablyPlaced_target hy)
      (midFibre_comp_δ t 0 1 ▸ isStablyPlaced_target hz)
      ((isStableSlab_midSlab_δ t 2).1 (exists_arrow hx hy).choose_spec)
      ((isStableSlab_midSlab_δ t 0).1 (exists_arrow hy' hz).choose_spec)).unique
        ((isStableSlab_midSlab_δ t 1).1 (exists_arrow hx' hz').choose_spec)

end OneBord

variable {M N : ClosedManifold k}

/-- A map to `ℝ^∞` at the height `c`. -/
def atHeight (a : M.carrier → ℕ → ℝ) (c : ℝ) (y : M.carrier) : TotalInf 1 0 :=
  (a y, fun _ => c, ExtSimplex.vertex 0)

/-- The points of a vertex at a height. -/
theorem range_atHeight {S : Set (TotalInf 1 0)} {c : ℝ} {a : M.carrier → ℕ → ℝ}
    (h : IsStablyPlaced (levelFibre c (ExtSimplex.vertex 0) S) a) :
    range (atHeight a c) = S ∩ {y | y.2.1 0 = c} := by
  obtain ⟨-, -, -, -, ha⟩ := h
  refine Set.ext fun y => ⟨?_, fun ⟨hy, hy'⟩ => ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨ha.subset (mem_range_self x), rfl⟩
  · have h1 : y = (y.1, (fun _ => c), ExtSimplex.vertex 0) :=
      Prod.ext rfl (Prod.ext (funext fun i => (congrArg y.2.1 (Subsingleton.elim i 0)).trans hy')
        (ExtSimplex.eq_vertex_zero _))
    obtain ⟨x, hx⟩ := ha.superset (show y.1 ∈ levelFibre c (ExtSimplex.vertex 0) S from h1 ▸ hy)
    refine ⟨x, Eq.trans ?_ h1.symm⟩
    rw [atHeight, hx]

/-- A closed manifold that is the fibre over the midpoint is embedded as this fibre. -/
theorem IsStablyPlaced.isEmbeddedClosedManifold {K : (Fin (1 + 0) → SimplexCategory)ᵒᵖ}
    {p : (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).obj K) _⦋0⦌} {a : M.carrier → ℕ → ℝ}
    (h : IsStablyPlaced (StablePBordTuple.midFibre p 0 (ExtSimplex.vertex 0)) a) :
    PBordGamma.IsEmbeddedClosedManifold (l := 0) p M (atHeight a (PBordGamma.midpoint p 0 0)) := by
  have hr := range_atHeight h
  obtain ⟨r, e, ⟨he, hei, hed⟩, hea, -⟩ := h
  have hs : ContMDiff (𝓡 k) 𝓘(ℝ, (Fin r → ℝ) × (Fin (1 + 0) → ℝ)) ∞
      fun y => (e y, fun _ : Fin (1 + 0) => PBordGamma.midpoint p 0 0) :=
    he.prodMk_space contMDiff_const
  exact ⟨r, fun y => (e y, fun _ => PBordGamma.midpoint p 0 0), hs,
    fun x y hxy => hei (congrArg Prod.fst hxy),
    fun x => injective_mfderiv_of_comp_eq hs contDiff_fst (fun _ => rfl) (hed x),
    fun x => Prod.ext (hea x).symm rfl, hr⟩

/-- The class of the part between two cutting points is that of a bordism embedded there. -/
theorem IsStableSlab.exists_isEmbeddedBordism {K : (Fin (1 + 0) → SimplexCategory)ᵒᵖ}
    {p : (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).obj K) _⦋0⦌} {u v : ℝ}
    (h : u < v ∧ ∃ j j', j ≤ j' ∧ u ∈ PBordGamma.cutInterval p 0 j ∧
      v ∈ PBordGamma.cutInterval p 0 j') {i : M.carrier → ℕ → ℝ}
    (hi : IsStablyPlaced (levelFibre u (ExtSimplex.vertex 0) (PBordGamma.total p 0)) i)
    {i' : N.carrier → ℕ → ℝ}
    (hi' : IsStablyPlaced (levelFibre v (ExtSimplex.vertex 0) (PBordGamma.total p 0)) i')
    {f : M ⟶ N}
    (hf : IsStableSlab (heightSlab u v (ExtSimplex.vertex 0) (PBordGamma.total p 0)) i i' f) :
    ∃ (W : Unoriented.BordismB M N) (J : W.carrier → TotalInf 1 0),
      PBordGamma.IsEmbeddedBordism p 0 u v W J ∧ J ∘ W.inEnd = atHeight i u ∧
        J ∘ W.outEnd = atHeight i' v ∧ f = Unoriented.BordismB.Hom.mk W := by
  obtain ⟨r, T, e, e', ⟨W, J, ⟨⟨hJ, hJi, hJd⟩, hJr, hJ0, hJ1⟩, rfl⟩, hT, he, he'⟩ := hf
  have hlt : 0 < v - u := sub_pos.2 h.1
  have hm : v - u ≠ 0 := hlt.ne'
  let A : (Fin r → ℝ) × ℝ → (Fin r → ℝ) × (Fin 1 → ℝ) := fun y =>
    (y.1, fun _ => (v - u) * y.2 + u)
  let A' : (Fin r → ℝ) × (Fin 1 → ℝ) → (Fin r → ℝ) × ℝ := fun y =>
    (y.1, (y.2 0 - u) / (v - u))
  have hA : ContDiff ℝ ∞ A := by fun_prop
  have hA' : ContDiff ℝ ∞ A' := by fun_prop
  have hA'A : ∀ y, A' (A y) = y := fun y => Prod.ext rfl <| by
    show ((v - u) * y.2 + u - u) / (v - u) = y.2
    field_simp
    ring
  have hs := hA.contMDiff.comp hJ
  let J' : W.carrier → TotalInf 1 0 := fun w =>
    Total.toInf ((A (J w)).1, (A (J w)).2, ExtSimplex.vertex 0)
  have hin : J' ∘ W.inEnd = atHeight i u := funext fun x => by
    show (extendZero r (J (W.inEnd x)).1, (fun _ => (v - u) * (J (W.inEnd x)).2 + u), _) =
      (i x, (fun _ => u), _)
    rw [hJ0, he, mul_zero, zero_add]
  have hout : J' ∘ W.outEnd = atHeight i' v := funext fun x => by
    show (extendZero r (J (W.outEnd x)).1, (fun _ => (v - u) * (J (W.outEnd x)).2 + u), _) =
      (i' x, (fun _ => v), _)
    rw [hJ1, he', mul_one, sub_add_cancel]
  refine ⟨W, J', ⟨h, r, A ∘ J, hs, fun x y h => hJi ?_,
    fun x => injective_mfderiv_of_comp_eq hs hA' (fun y => hA'A (J y)) (hJd x),
    fun _ => rfl, ?_, ?_, ?_⟩, hin, hout, rfl⟩
  · exact (hA'A _).symm.trans ((congrArg A' h).trans (hA'A _))
  · rw [← hJr] at hT
    refine Set.ext fun y => ⟨?_, fun ⟨hy, hy0, hy1⟩ => ?_⟩
    · rintro ⟨w, rfl⟩
      have h1 := hT.subset ⟨J w, mem_range_self w, rfl⟩
      have h2 : (J w).2 ∈ Icc (0 : ℝ) 1 := h1.2
      refine ⟨h1.1, ?_, ?_⟩
      · show u ≤ (v - u) * (J w).2 + u
        nlinarith [h2.1]
      · show (v - u) * (J w).2 + u ≤ v
        nlinarith [h2.2]
    · have ht : (v - u) * ((y.2.1 0 - u) / (v - u)) + u = y.2.1 0 := by
        field_simp
        ring
      have h1 : y = (y.1, (fun _ => (v - u) * ((y.2.1 0 - u) / (v - u)) + u),
          ExtSimplex.vertex 0) :=
        Prod.ext rfl (Prod.ext (funext fun i => (congrArg y.2.1
          (Subsingleton.elim (α := Fin 1) i 0)).trans ht.symm) (ExtSimplex.eq_vertex_zero _))
      have h2 : (y.2.1 0 - u) / (v - u) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.2 hy0) hlt.le, (div_le_one hlt).2 (sub_le_sub_right hy1 _)⟩
      have h3 : (y.1, (y.2.1 0 - u) / (v - u)) ∈ slabPoint '' range J := by
        rw [hT]
        refine And.intro ?_ h2
        rw [h1] at hy
        exact hy
      obtain ⟨-, ⟨w, rfl⟩, hw⟩ := h3
      refine ⟨w, Eq.trans ?_ h1.symm⟩
      have hw1 : extendZero r (J w).1 = y.1 := congrArg Prod.fst hw
      have hw2 : (J w).2 = (y.2.1 0 - u) / (v - u) := congrArg Prod.snd hw
      show (extendZero r (J w).1, (fun _ => (v - u) * (J w).2 + u), _) = _
      rw [hw1, hw2]
  · rw [hin]
    exact range_atHeight hi
  · rw [hout]
    exact range_atHeight hi'

/-- The class of the part of an arrow between its midpoints is that of a slab. -/
theorem IsStableSlab.isSlabClass {a : ((OneBord k).zeroSlice _⦋1⦌) _⦋0⦌} {i : M.carrier → ℕ → ℝ}
    {i' : N.carrier → ℕ → ℝ}
    (hi : IsStablyPlaced ((OneBord.tuple a).midFibre 0 (ExtSimplex.vertex 0)) i)
    (hi' : IsStablyPlaced ((OneBord.tuple a).midFibre (Fin.last _) (ExtSimplex.vertex 0)) i')
    {f : M ⟶ N} (hf : IsStableSlab ((OneBord.tuple a).midSlab 0 (Fin.last _)
      (ExtSimplex.vertex 0)) i i' f) :
    OneBord.IsSlabClass a (atHeight i (PBordGamma.midpoint a 0 0))
      (atHeight i' (PBordGamma.midpoint a 0 (Fin.last _))) f := by
  refine ⟨fun h => hf.exists_isEmbeddedBordism (PBordGamma.midpoint_lt_and_exists_cutInterval h) hi
    hi', fun h => ⟨hi.isEmbeddedClosedManifold, ?_⟩⟩
  have hm : (OneBord.tuple a).midHeight (Fin.last _) (ExtSimplex.vertex 0) =
      (OneBord.tuple a).midHeight 0 (ExtSimplex.vertex 0) := h.symm
  rw [StablePBordTuple.midFibre, hm] at hi'
  rw [StablePBordTuple.midSlab, hm, heightSlab_self] at hf
  obtain ⟨φ, hφ⟩ := hi.exists_diffeo hi'
  refine ⟨φ, funext fun x => ?_, hf.unique (hi.isStableSlab φ hφ)⟩
  show (i' (φ x), (fun _ => PBordGamma.midpoint a 0 (Fin.last _)), _) = (i x, (fun _ => _), _)
  rw [hφ, h]

/-- The fibre of an object, in the level `0` of the direction of the arrows. -/
theorem OneBord.isStablyPlaced_objZero (x : (OneBord k).Obj) :
    IsStablyPlaced (StablePBordTuple.midFibre x 0 (ExtSimplex.vertex 0))
      (OneBord.fibreMap (NUpleSimplicialSpace.objZero _ x)) := by
  have h := OneBord.isStablyPlaced_fibreMap (NUpleSimplicialSpace.objZero _ x)
  rwa [show (OneBord.tuple (NUpleSimplicialSpace.objZero _ x)).midFibre 0 (ExtSimplex.vertex 0) =
    StablePBordTuple.midFibre x 0 (ExtSimplex.vertex 0) from StablePBordTuple.midFibre_reindex x
      (fun i => (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)) i).toOrderHom) 0 _] at h

/-- **Reading off fibres and slabs is a functor.** The functor of the values sends objects to their
fibres over the midpoints and arrows to the slabs between their midpoints. -/
theorem isMidpointFibreFunctor_edgeValues (k : ℕ) :
    IsMidpointFibreFunctor k (OneBord.edgeValues k).functor := by
  refine ⟨fun x => atHeight (OneBord.fibreMap (NUpleSimplicialSpace.objZero _ x))
    (PBordGamma.midpoint x 0 0),
    fun x => (OneBord.isStablyPlaced_objZero x).isEmbeddedClosedManifold, fun a => ?_⟩
  have hs := (OneBord.objZero_endObj (edgeSource _ a)).symm
  have ht := (OneBord.objZero_endObj (edgeTarget _ a)).symm
  have h := (OneBord.exists_arrow hs ht).choose_spec
  refine (OneBord.edgeValues k).functor_map_homOfEdge a hs ht ▸ ?_
  exact IsStableSlab.isSlabClass (a := a) (OneBord.isStablyPlaced_source hs)
    (OneBord.isStablyPlaced_target ht) h

end HigherBord
