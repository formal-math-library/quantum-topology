/-
The spectrum that represents stable cocycles is an Omega-spectrum.
-/
import Canon.Lemmas.ComplementaryLemmas.StableCocycle.Interval
import Canon.Lemmas.ComplementaryLemmas.StableCocycle.Loop
import Canon.Lemmas.SSet.KanOfAddCommGroup

/-!
# The spectrum that represents stable cocycles is an `Ω`-spectrum

Exchanging the two coordinates of a double loop in a simplicial abelian group is homotopic to the
sign `-1`, by an explicit homotopy. The exchange of two letters acts by the same sign. So the
retraction of the spectrum of loops is a homotopy inverse of the adjoint structure maps.

## Main statements

* `ComplementaryLemmas.StableCocycle.isOmegaSpectrum_space`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open SSet.SymmetricSpectrum ComplementaryLemmas.SymmetricSmash

noncomputable section

namespace ComplementaryLemmas.StableCocycle

section Level

variable {q n : ℕ} {L Z : SSet.{u}} {K : L.Subcomplex} {E : SSet.SymmetricSpectrum.{u}}

/-- A map to a level of a spectrum of maps from `L`, from its values. -/
def levelLift (g : Z ⊗ L ⟶ E.X (n + q))
    (hg : ∀ k (z : Z.obj k) (l : L.obj k), l ∈ K.obj k → g.app k (z, l) = pt E (n + q) k) :
    Z ⟶ (cotensor q K E).X n where
  app k := TypeCat.ofHom fun z => Cofamily.mk (fun {k'} θ l => g.app k' (Z.map θ z, l))
    (fun θ η l => (map_app g η _).trans (congrArg (fun z => g.app _ (z, L.map η l))
      (Functor.map_comp_apply Z θ η z).symm)) (fun θ l hl => hg _ _ l hl)
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun z => by
    refine coval_ext fun k'' η l => ?_
    exact congrArg (fun z => g.app k'' (z, l)) (Functor.map_comp_apply Z θ η z).symm

/-- The values of a map to a level of a spectrum of maps. -/
theorem coval_levelLift (g : Z ⊗ L ⟶ E.X (n + q))
    (hg : ∀ k (z : Z.obj k) (l : L.obj k), l ∈ K.obj k → g.app k (z, l) = pt E (n + q) k)
    {k : SimplexCategoryᵒᵖ} (z : Z.obj k) (l : L.obj k) :
    coval ((levelLift g hg).app k z) (𝟙 k) l = g.app k (z, l) :=
  congrArg (fun z => g.app k (z, l)) (Functor.map_id_apply Z k z)

/-- Maps to a level of a spectrum of maps with the same values are equal. -/
theorem level_hom_ext {f g : Z ⟶ (cotensor q K E).X n}
    (h : ∀ k (z : Z.obj k) (l : L.obj k),
      coval (f.app k z) (𝟙 k) l = coval (g.app k z) (𝟙 k) l) : f = g := by
  have e (f : Z ⟶ (cotensor q K E).X n) {k k' : SimplexCategoryᵒᵖ} (z : Z.obj k) (θ : k ⟶ k')
      (l : L.obj k') : coval (f.app k z) θ l = coval (f.app k' (Z.map θ z)) (𝟙 k') l := by
    refine Eq.trans ?_ (congrArg (fun φ => coval φ (𝟙 k') l) (map_app f θ z))
    exact congrArg (fun η => coval (f.app k z) η l) (Category.comp_id θ).symm
  exact NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun z => coval_ext fun k' θ l =>
    (e f z θ l).trans ((h k' _ l).trans (e g z θ l).symm))

end Level

variable {V : Type u} [AddCommGroup V] {n : ℕ} {k k' : SimplexCategoryᵒᵖ}

/-! ### Exchanging the coordinates of a double loop -/

/-- A loop, suspended. -/
def suspend (φ : ((loopSpectrum (space V)).X n).obj k) (t s : (Δ[1] : SSet.{u}).obj k) :
    cocycles V (cell (n + 2) k) :=
  toCocycle (st (coval (q := 1) φ (𝟙 k) t) s)

/-- A suspended loop vanishes on the boundary of the first interval. -/
theorem suspend_left (φ : ((loopSpectrum (space V)).X n).obj k) (i : Fin 2)
    (s : (Δ[1] : SSet.{u}).obj k) : suspend φ (vertex i k) s = 0 :=
  (congrArg (fun e => toCocycle (st e s)) (coval_zero φ (𝟙 k) (vertex_mem_boundary i k))).trans
    (st_pt (X := space V) s)

/-- A suspended loop vanishes on the boundary of the second interval. -/
theorem suspend_right (φ : ((loopSpectrum (space V)).X n).obj k) (i : Fin 2)
    (t : (Δ[1] : SSet.{u}).obj k) : suspend φ t (vertex i k) = 0 :=
  st_boundary (X := space V) (coval (q := 1) φ (𝟙 k) t) (vertex_mem_boundary i k)

/-- The homotopy between a suspended loop and the negative of the exchanged one. -/
def swing (φ : ((loopSpectrum (space V)).X n).obj k) (r t s : (Δ[1] : SSet.{u}).obj k) :
    cocycles V (cell (n + 2) k) :=
  suspend φ t s - suspend φ (mn (mn t s) r) (mx t s) - suspend φ (mx t s) (mn (mn t s) r)

/-- The homotopy does not change under the exchange of the intervals, up to a suspended loop. -/
theorem swing_eq (φ : ((loopSpectrum (space V)).X n).obj k) (r t s : (Δ[1] : SSet.{u}).obj k) :
    swing φ r t s = suspend φ t s - suspend φ s t + swing φ r s t := by
  rw [swing, swing, mn_comm s, mx_comm s]
  abel

/-- The homotopy vanishes on the boundary of the first interval. -/
theorem swing_left (φ : ((loopSpectrum (space V)).X n).obj k) (i : Fin 2)
    (r s : (Δ[1] : SSet.{u}).obj k) : swing φ r (vertex i k) s = 0 := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simp only [swing, vertex_zero_mn, vertex_zero_mx, suspend_left, suspend_right, sub_zero]
  · simp only [swing, vertex_one_mn, vertex_one_mx, suspend_left, suspend_right, sub_zero]

/-- The homotopy vanishes on the boundary of the second interval. -/
theorem swing_right (φ : ((loopSpectrum (space V)).X n).obj k) (i : Fin 2)
    (r t : (Δ[1] : SSet.{u}).obj k) : swing φ r t (vertex i k) = 0 := by
  rw [swing_eq, suspend_left, suspend_right, swing_left, sub_zero, add_zero]

/-- The start of the homotopy. -/
theorem swing_zero (φ : ((loopSpectrum (space V)).X n).obj k) (t s : (Δ[1] : SSet.{u}).obj k) :
    swing φ (vertex 0 k) t s = suspend φ t s := by
  rw [swing, mn_comm _ (vertex 0 k), vertex_zero_mn, suspend_left, suspend_right, sub_zero,
    sub_zero]

/-- The end of the homotopy. -/
theorem swing_one (φ : ((loopSpectrum (space V)).X n).obj k) (t s : (Δ[1] : SSet.{u}).obj k) :
    swing φ (vertex 1 k) t s = -suspend φ s t := by
  rw [swing, mn_comm _ (vertex 1 k), vertex_one_mn]
  obtain ⟨h, h'⟩ | ⟨h, h'⟩ := mn_mx t s
  · rw [h, h']
    abel
  · rw [h, h']
    abel

/-- The simplicial operators on a suspended loop. -/
theorem map_suspend (θ : k ⟶ k') (φ : ((loopSpectrum (space V)).X n).obj k)
    (t s : (Δ[1] : SSet.{u}).obj k) :
    pull (point (((cell (n + 2) k).X (n + 2)).map θ (gen (n + 2) k))) (suspend φ t s) =
      suspend (((loopSpectrum (space V)).X n).map θ φ) ((Δ[1] : SSet.{u}).map θ t)
        ((Δ[1] : SSet.{u}).map θ s) :=
  (map_st (X := space V) θ (coval (q := 1) φ (𝟙 k) t) s).trans
    (congrArg (fun e => toCocycle (st e ((Δ[1] : SSet.{u}).map θ s))) (map_coval φ θ t))

/-- The simplicial operators on the homotopy. -/
theorem map_swing (θ : k ⟶ k') (φ : ((loopSpectrum (space V)).X n).obj k)
    (r t s : (Δ[1] : SSet.{u}).obj k) :
    pull (point (((cell (n + 2) k).X (n + 2)).map θ (gen (n + 2) k))) (swing φ r t s) =
      swing (((loopSpectrum (space V)).X n).map θ φ) ((Δ[1] : SSet.{u}).map θ r)
        ((Δ[1] : SSet.{u}).map θ t) ((Δ[1] : SSet.{u}).map θ s) := by
  rw [swing, map_sub, map_sub, map_suspend, map_suspend, map_suspend]
  rfl

/-- The simplices of the boundary of the interval are vertices. -/
theorem exists_eq_vertex {t : (Δ[1] : SSet.{u}).obj k}
    (ht : t ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k) : ∃ i, t = vertex i k :=
  (eq_vertex_of_mem_boundary ht).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩

variable (V n) in
/-- The homotopy, as a map to the next level of the spectrum of loops. -/
def swingLoop : ((loopSpectrum (space V)).X n ⊗ Δ[1]) ⊗ Δ[1] ⟶ (loopSpectrum (space V)).X (n + 1) :=
  levelLift (q := 1) (n := n + 1)
    { app k := TypeCat.ofHom fun x => swing x.1.1.1 x.1.1.2 x.1.2 x.2
      naturality k k' θ := ConcreteCategory.hom_ext _ _ fun x =>
        (map_swing θ x.1.1.1 x.1.1.2 x.1.2 x.2).symm }
    (fun k x s hs => by
      obtain ⟨i, rfl⟩ := exists_eq_vertex hs
      exact swing_right x.1.1 i x.1.2 x.2)

variable (V n) in
/-- The homotopy on a level of the spectrum of loops. -/
def swingHomotopy : (loopSpectrum (space V)).X n ⊗ Δ[1] ⟶ (loopSpectrum (space V)).X n :=
  levelLift (swingLoop V n ≫ Hom.app (retraction V) (n + 1)) (fun k x t ht => by
    obtain ⟨i, rfl⟩ := exists_eq_vertex ht
    refine (congrArg ((Hom.app (retraction V) (n + 1)).app k) ?_).trans
      (hom_pt (retraction V) (n + 1) k)
    refine coval_ext fun k' θ s => ?_
    exact (congrArg (fun t => swing (((loopSpectrum (space V)).X n).map θ x.1)
      ((Δ[1] : SSet.{u}).map θ x.2) t s) (map_vertex i θ)).trans (swing_left _ i _ s))

/-- The values of the adjoint structure maps. -/
theorem coval_loopUnit {E : SSet.SymmetricSpectrum.{u}} (x : (E.X n).obj k)
    (t : (Δ[1] : SSet.{u}).obj k) :
    coval (q := 1) ((Hom.app (loopUnit E) n).app k x) (𝟙 k) t = st x t :=
  congrArg (fun z => st z t) (Functor.map_id_apply (E.X n) k x)

/-- The values of the homotopy. -/
theorem coval_swingLoop (x : (((loopSpectrum (space V)).X n ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).obj k)
    (s : (Δ[1] : SSet.{u}).obj k) : coval (q := 1) (n := n + 1) ((swingLoop V n).app k x) (𝟙 k) s =
      swing x.1.1 x.1.2 x.2 s := by
  rw [swingLoop, coval_levelLift]
  rfl

/-- The start of the homotopy is a suspended loop. -/
theorem ι₀_swingLoop : SSet.ι₀ ▷ Δ[1] ≫ swingLoop V n =
    evalLoop (space V) n ≫ Hom.app (loopUnit (space V)) (n + 1) := by
  refine level_hom_ext (q := 1) (n := n + 1) fun k x s => ?_
  refine (coval_swingLoop ((x.1, vertex 0 k), x.2) s).trans ((swing_zero x.1 x.2 s).trans ?_)
  exact (coval_loopUnit (E := space V) (coval (q := 1) x.1 (𝟙 k) x.2) s).symm

/-- The end of the homotopy is the structure map of loops. -/
theorem ι₁_swingLoop : SSet.ι₁ ▷ Δ[1] ≫ swingLoop V n = (loopSpectrum (space V)).σ n := by
  refine level_hom_ext (q := 1) (n := n + 1) fun k x s => ?_
  refine (coval_swingLoop ((x.1, vertex 1 k), x.2) s).trans ((swing_one x.1 x.2 s).trans ?_)
  refine Eq.trans ?_ (coval_st x.1 x.2 s).symm
  rw [turn_one]
  exact (toCocycle_mv (sign_swp n) _).symm

/-- The values of the homotopy on a level of the spectrum of loops. -/
theorem coval_swingHomotopy (x : ((loopSpectrum (space V)).X n ⊗ Δ[1] : SSet.{u}).obj k)
    (t : (Δ[1] : SSet.{u}).obj k) : coval ((swingHomotopy V n).app k x) (𝟙 k) t =
      (Hom.app (retraction V) (n + 1)).app k ((swingLoop V n).app k (x, t)) := by
  rw [swingHomotopy, coval_levelLift]
  rfl

/-- The homotopy starts at the identity. -/
theorem ι₀_swingHomotopy : SSet.ι₀ ≫ swingHomotopy V n = 𝟙 _ := by
  refine level_hom_ext fun k φ t => ?_
  refine (coval_swingHomotopy (φ, vertex 0 k) t).trans ?_
  refine (congrArg ((Hom.app (retraction V) (n + 1)).app k) (app_eq ι₀_swingLoop k (φ, t))).trans ?_
  exact app_eq (congrArg (fun f => Hom.app f (n + 1)) (loopUnit_retraction (V := V))) k
    (coval (q := 1) φ (𝟙 k) t)

/-- The homotopy ends at the retraction, followed by the adjoint structure map. -/
theorem ι₁_swingHomotopy : SSet.ι₁ ≫ swingHomotopy V n =
    Hom.app (retraction V) n ≫ Hom.app (loopUnit (space V)) n := by
  refine level_hom_ext fun k φ t => ?_
  refine (coval_swingHomotopy (φ, vertex 1 k) t).trans ?_
  refine (congrArg ((Hom.app (retraction V) (n + 1)).app k) (app_eq ι₁_swingLoop k (φ, t))).trans ?_
  refine (hom_st (retraction V) φ t).trans ?_
  exact (coval_loopUnit (E := space V) ((Hom.app (retraction V) n).app k φ) t).symm

variable (V) in
/-- The adjoint structure maps are weak equivalences. -/
theorem isWeakEquivalence_loopUnit_space (n : ℕ) :
    HigherCat.IsWeakEquivalence (Hom.app (loopUnit (space V)) n) :=
  HigherCat.isWeakEquivalence_of_homotopyInverse _ (Hom.app (retraction V) n)
    (congrArg (fun f => HigherCat.HomotopyClass.mk (Hom.app f n)) loopUnit_retraction)
    (HigherCat.HomotopyClass.mk_eq_of_homotopy
      (Cone.homotopyOf _ ι₀_swingHomotopy ι₁_swingHomotopy)).symm

variable (V) in
/-- The spectrum that represents stable cocycles is an `Ω`-spectrum. -/
theorem isOmegaSpectrum_space : IsOmegaSpectrum (space V) := fun n => by
  let _ (k : SimplexCategoryᵒᵖ) : AddCommGroup (((space V).X n).obj k) := group n k
  refine ⟨SSet.kanComplex_of_addCommGroup _ fun θ x y => ?_, ?_⟩
  · exact map_add (pull (point (((cell n _).X n).map θ (gen n _)))) x y
  · rw [SSet.Ulift.isWeakEquivalence_iff_higherCat, ← loopUnit_loopIso]
    exact (isWeakEquivalence_loopUnit_space V n).comp (HigherCat.isWeakEquivalence_of_isIso _)

end ComplementaryLemmas.StableCocycle
