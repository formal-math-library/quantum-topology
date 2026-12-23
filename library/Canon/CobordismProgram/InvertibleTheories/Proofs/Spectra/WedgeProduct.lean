import Canon.Lemmas.CobordismProgram.SpectrumMaps.Invariance
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.RepresentableWedge
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.WedgeProduct.Squares
import Canon.Lemmas.HigherCat.GammaOfFun

/-!
# The wedge of copies in the spectrum of maps out of many points

A simplex of the `n`-th level of the spectrum of maps out of `⟨m⟩` is an `m`-tuple in `S^n`.  The
tuples in which two coordinates that are not the base point both come after the first `j` form a
subspectrum, the whole spectrum for `j = 0` and the wedge for `j = m`.  Suspending the coordinates
after the first `j + 1` by the smaller of two parameters gives squares that lead from the stage
`j` into the next, so restriction to the wedge is a weak equivalence of the spaces of maps into
an Ω-spectrum.

## Main statements

* `CobordismProgram.isWeakEquivalence_restriction_segalWedgeMap`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismProgram

open CoherentSpectrumMap coherentMapsSpace

namespace WedgeProduct

/-- The constant pointed map. -/
def constantHom (m r : ℕ) : @Quiver.Hom SegalGamma _ (m : ℕ) (r : ℕ) :=
  InducedCategory.homMk { toFun := fun _ => 0, map_point := rfl }

/-- A pointed map keeps the base point. -/
theorem toFun_zero {m r : ℕ} (f : @Quiver.Hom SegalGamma _ (m : ℕ) (r : ℕ)) :
    (f.hom.toFun (0 : Fin (m + 1)) : Fin (r + 1)) = 0 :=
  f.hom.map_point

/-- A composite through `⟨0⟩` is constant. -/
theorem comp_fromZero {m r : ℕ} (f : @Quiver.Hom SegalGamma _ (m : ℕ) (0 : ℕ))
    (g : @Quiver.Hom SegalGamma _ (0 : ℕ) (r : ℕ)) : f ≫ g = constantHom m r :=
  SegalGamma.hom_ext fun q =>
      (congrArg g.hom.toFun (Fin.fin_one_eq_zero (f.hom.toFun q : Fin 1))).trans
    g.hom.map_point

/-- Two coordinates off the base point both come after the first `j`. -/
def Staged (j : ℕ) {m r : ℕ} (f : @Quiver.Hom SegalGamma _ (m : ℕ) (r : ℕ)) : Prop :=
  ∀ p q : Fin (m + 1), (f.hom.toFun p : Fin (r + 1)) ≠ 0 →
    (f.hom.toFun q : Fin (r + 1)) ≠ 0 → p ≠ q → j < p.val ∧ j < q.val

/-- Composing keeps the stage. -/
theorem Staged.comp {j m r s : ℕ} {f : @Quiver.Hom SegalGamma _ (m : ℕ) (r : ℕ)}
    (hf : Staged j f) (g : @Quiver.Hom SegalGamma _ (r : ℕ) (s : ℕ)) : Staged j (f ≫ g) :=
  fun p q hp hq => hf p q
    (fun h => hp ((congrArg g.hom.toFun h).trans g.hom.map_point))
    (fun h => hq ((congrArg g.hom.toFun h).trans g.hom.map_point))

/-- Later stages are smaller. -/
theorem Staged.of_succ {j m r : ℕ} {f : @Quiver.Hom SegalGamma _ (m : ℕ) (r : ℕ)}
    (hf : Staged (j + 1) f) : Staged j f :=
  fun p q hp hq hpq => ⟨Nat.lt_of_succ_lt (hf p q hp hq hpq).1,
    Nat.lt_of_succ_lt (hf p q hp hq hpq).2⟩

/-- Every map is in the stage `0`. -/
theorem staged_zero {m r : ℕ} (f : @Quiver.Hom SegalGamma _ (m : ℕ) (r : ℕ)) : Staged 0 f :=
  fun p q hp hq _ => ⟨Nat.pos_of_ne_zero fun h => hp (by
      rw [show p = 0 from Fin.ext h]; exact toFun_zero f),
    Nat.pos_of_ne_zero fun h => hq (by rw [show q = 0 from Fin.ext h]; exact toFun_zero f)⟩

/-- The constant map is in every stage. -/
theorem staged_constantHom (j m r : ℕ) : Staged j (constantHom m r) :=
  fun _ _ hp => absurd rfl hp

/-- The map equal to `g` up to the index `j` and to `h` after it. -/
def piecewise (j : ℕ) {m r : ℕ} (g h : @Quiver.Hom SegalGamma _ (m : ℕ) (r : ℕ)) :
    @Quiver.Hom SegalGamma _ (m : ℕ) (r : ℕ) :=
  InducedCategory.homMk
    { toFun := fun q : Fin (m + 1) =>
        (if q.val ≤ j then g.hom.toFun q else h.hom.toFun q : Fin (r + 1))
      map_point := (if_pos (Nat.zero_le j)).trans g.hom.map_point }

/-- The values up to the index. -/
theorem piecewise_of_le {j m r : ℕ} (g h : @Quiver.Hom SegalGamma _ (m : ℕ) (r : ℕ))
    {q : Fin (m + 1)} (hq : q.val ≤ j) :
    ((piecewise j g h).hom.toFun q : Fin (r + 1)) = g.hom.toFun q :=
  if_pos hq

/-- The values after the index. -/
theorem piecewise_of_lt {j m r : ℕ} (g h : @Quiver.Hom SegalGamma _ (m : ℕ) (r : ℕ))
    {q : Fin (m + 1)} (hq : j < q.val) :
    ((piecewise j g h).hom.toFun q : Fin (r + 1)) = h.hom.toFun q :=
  if_neg (not_le.2 hq)

/-- The piecewise map of one map is that map. -/
theorem piecewise_self {j m r : ℕ} (g : @Quiver.Hom SegalGamma _ (m : ℕ) (r : ℕ)) :
    piecewise j g g = g :=
  SegalGamma.hom_ext fun _ => ite_self _

/-- Composition acts on the pieces. -/
theorem piecewise_comp {j m r s : ℕ} (g h : @Quiver.Hom SegalGamma _ (m : ℕ) (r : ℕ))
    (k : @Quiver.Hom SegalGamma _ (r : ℕ) (s : ℕ)) :
    piecewise j g h ≫ k = piecewise j (g ≫ k) (h ≫ k) :=
  SegalGamma.hom_ext fun _ => apply_ite k.hom.toFun _ _ _

variable {m n : ℕ} {k l : SimplexCategoryᵒᵖ}

/-- The tuple of a simplex of a level of the spectrum of maps out of `⟨m⟩`. -/
def tuple : (deloopingLevel (representableGamma (m : ℕ)) n).obj k →
    @Quiver.Hom SegalGamma _ (m : ℕ) ((sphereIndex n).obj k) :=
  Quot.lift (fun o => Option.elim o (constantHom m _) id) (by
    rintro _ _ ⟨rfl, f, rfl⟩
    exact comp_fromZero f _)

/-- The simplex of a tuple. -/
def ofTuple (f : @Quiver.Hom SegalGamma _ (m : ℕ) ((sphereIndex n).obj k)) :
    (deloopingLevel (representableGamma (m : ℕ)) n).obj k :=
  Quot.mk _ (some f)

/-- A simplex is the simplex of its tuple. -/
theorem ofTuple_tuple (x : (deloopingLevel (representableGamma (m : ℕ)) n).obj k) :
    ofTuple (tuple x) = x := by
  obtain ⟨_ | f⟩ := x
  · exact Quot.sound ⟨rfl, InducedCategory.homMk { toFun := fun _ => 0, map_point := rfl },
      congrArg some (comp_fromZero _ _).symm⟩
  · rfl

/-- The tuple of a face or degeneracy. -/
theorem tuple_map (θ : k ⟶ l) (x : (deloopingLevel (representableGamma (m : ℕ)) n).obj k) :
    tuple ((deloopingLevel (representableGamma (m : ℕ)) n).map θ x) =
      tuple x ≫ (sphereIndex n).map θ := by
  obtain ⟨_ | f⟩ := x
  · exact SegalGamma.hom_ext fun _ => ((sphereIndex n).map θ).hom.map_point.symm
  · rfl

/-- The tuple of the suspension. -/
theorem tuple_σ (x : (deloopingLevel (representableGamma (m : ℕ)) n).obj k)
    (e : (Δ[1] : SSet.{0}).obj k) :
    tuple (((representableSpectrum (m : ℕ)).σ n).app k (x, e)) = tuple x ≫ sliceMap n e := by
  obtain ⟨_ | f⟩ := x
  · exact SegalGamma.hom_ext fun _ => (sliceMap n e).hom.map_point.symm
  · rfl

/-- At the ends of the interval the slice is the base point. -/
theorem comp_sliceMap_boundary (f : @Quiver.Hom SegalGamma _ (m : ℕ) ((sphereIndex n).obj k))
    {e : (Δ[1] : SSet.{0}).obj k} (he : e ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj k) :
    f ≫ sliceMap n e = constantHom m _ := by
  obtain ⟨a, b, h⟩ := exists_sliceMap_eq n e he
  rw [h, ← Category.assoc]
  exact comp_fromZero _ b

/-- The tuples of the stage `j`, in one level. -/
def stageLevel (j m n : ℕ) : (deloopingLevel (representableGamma (m : ℕ)) n).Subcomplex where
  obj k := {x | Staged j (tuple x)}
  map θ x hx := by
    change Staged j (tuple _)
    rw [tuple_map]
    exact Staged.comp hx _

/-- The subspectrum of the stage `j`. -/
def stage (j m : ℕ) : SSet.Spectrum.{0} :=
  SSet.Spectrum.mk (fun n => (stageLevel j m n : SSet.{0}))
    (fun n => SSet.Subcomplex.lift ((representableSpectrum (m : ℕ)).base n) (by
      rintro k _ ⟨_, rfl⟩
      exact staged_constantHom j m _))
    (fun n => SSet.Subcomplex.lift
      ((stageLevel j m n).ι ▷ Δ[1] ≫ (representableSpectrum (m : ℕ)).σ n) (by
        rintro k _ ⟨⟨⟨x, hx⟩, e⟩, rfl⟩
        change Staged j (tuple (((representableSpectrum (m : ℕ)).σ n).app k (x, e)))
        rw [tuple_σ]
        exact Staged.comp hx _))
    (fun n => by
      ext k ⟨_, e⟩
      exact Subtype.ext (σ_base_apply (representableSpectrum (m : ℕ)) n k e))
    (fun n => by
      ext k ⟨⟨x, hx⟩, e⟩
      exact Subtype.ext (σ_boundary_apply (representableSpectrum (m : ℕ)) n k x e.2))

/-- The inclusion of a stage. -/
def stageι (j m : ℕ) : stage j m ⟶ representableSpectrum (m : ℕ) :=
  SSet.Spectrum.Hom.mk (fun n => (stageLevel j m n).ι) (fun _ => rfl) (fun _ => rfl)

/-- The inclusion of a stage in the one before. -/
def stageStep (j m : ℕ) : stage (j + 1) m ⟶ stage j m :=
  SSet.Spectrum.Hom.mk
    (fun _ => SSet.Subcomplex.homOfLE fun _ _ hx => Staged.of_succ hx)
    (fun _ => rfl) (fun _ => rfl)

/-- The suspended tuple of a square: the first `j + 1` coordinates by `e`, the later ones by the
smaller of `t` and `e`. -/
def squareTuple (j : ℕ) (f : @Quiver.Hom SegalGamma _ (m : ℕ) ((sphereIndex n).obj k))
    (t e : (Δ[1] : SSet.{0}).obj k) :
    @Quiver.Hom SegalGamma _ (m : ℕ) ((sphereIndex (n + 1)).obj k) :=
  piecewise (j + 1) (f ≫ sliceMap n e) (f ≫ sliceMap n (intervalMin.app k (t, e)))

/-- The minimum with the end `1` on the left is the other time. -/
theorem intervalMin_one_left (e : (Δ[1] : SSet.{0}).obj k) :
    intervalMin.app k (intervalEnd 1 k, e) = e := by
  refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i => ?_)))
  exact min_eq_right (Fin.le_last _)

/-- The squares are natural. -/
theorem squareTuple_map (j : ℕ) (f : @Quiver.Hom SegalGamma _ (m : ℕ) ((sphereIndex n).obj k))
    (t e : (Δ[1] : SSet.{0}).obj k) (θ : k ⟶ l) :
    squareTuple j f t e ≫ (sphereIndex (n + 1)).map θ =
      squareTuple j (f ≫ (sphereIndex n).map θ) ((Δ[1] : SSet.{0}).map θ t)
        ((Δ[1] : SSet.{0}).map θ e) := by
  have h : ∀ s : (Δ[1] : SSet.{0}).obj k, (f ≫ sliceMap n s) ≫ (sphereIndex (n + 1)).map θ =
      (f ≫ (sphereIndex n).map θ) ≫ sliceMap n ((Δ[1] : SSet.{0}).map θ s) := fun s => by
    rw [Category.assoc, sliceMap_naturality, Category.assoc]
  refine (piecewise_comp _ _ _).trans ?_
  rw [h, h]
  rfl

/-- Coordinates after the first stay in the stage. -/
theorem staged_squareTuple {i j : ℕ} {f : @Quiver.Hom SegalGamma _ (m : ℕ) ((sphereIndex n).obj k)}
    (hf : Staged i f) (t e : (Δ[1] : SSet.{0}).obj k) : Staged i (squareTuple j f t e) := by
  intro p q hp hq
  have key : ∀ r : Fin (m + 1), ((squareTuple j f t e).hom.toFun r : Fin _) ≠ 0 →
      (f.hom.toFun r : Fin _) ≠ 0 := fun r hr h0 => hr (by
    by_cases hrj : r.val ≤ j + 1
    · exact (piecewise_of_le _ _ hrj).trans
        ((congrArg (sliceMap n e).hom.toFun h0).trans (sliceMap n e).hom.map_point)
    · exact (piecewise_of_lt _ _ (not_le.1 hrj)).trans
        ((congrArg (sliceMap n (intervalMin.app k (t, e))).hom.toFun h0).trans
          (sliceMap n _).hom.map_point))
  exact hf p q (key p hp) (key q hq)

/-- At `t = 0` a square lies in the next stage. -/
theorem staged_squareTuple_bottom {j : ℕ}
    {f : @Quiver.Hom SegalGamma _ (m : ℕ) ((sphereIndex n).obj k)} (hf : Staged j f)
    (e : (Δ[1] : SSet.{0}).obj k) : Staged (j + 1) (squareTuple j f (intervalEnd 0 k) e) := by
  intro p q hp hq hpq
  have key : ∀ r : Fin (m + 1),
      ((squareTuple j f (intervalEnd 0 k) e).hom.toFun r : Fin _) ≠ 0 → r.val ≤ j + 1 := by
    refine fun r hr => not_lt.1 fun h => hr ((piecewise_of_lt _ _ h).trans ?_)
    rw [SpectrumCone.intervalMin_zero_left,
      comp_sliceMap_boundary f (intervalEnd_mem_boundary 0 k)]
    rfl
  have h := staged_squareTuple hf (intervalEnd 0 k) e p q hp hq hpq
  exact absurd (Fin.ext (by have := key p hp; have := key q hq; omega)) hpq

/-- At the ends of `e` a square lies in the next stage. -/
theorem staged_squareTuple_side {j : ℕ}
    (f : @Quiver.Hom SegalGamma _ (m : ℕ) ((sphereIndex n).obj k))
    (t : (Δ[1] : SSet.{0}).obj k) {e : (Δ[1] : SSet.{0}).obj k}
    (he : e ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj k) :
    Staged (j + 1) (squareTuple j f t e) := by
  intro p q hp hq _
  have key : ∀ r : Fin (m + 1), ((squareTuple j f t e).hom.toFun r : Fin _) ≠ 0 →
      j + 1 < r.val := by
    refine fun r hr => not_le.1 fun h => hr ((piecewise_of_le _ _ h).trans ?_)
    rw [comp_sliceMap_boundary f he]
    rfl
  exact ⟨key p hp, key q hq⟩

/-- The squares leading from the stage `j` into the next. -/
def squares (j m n : ℕ) : ((stage j m).X n ⊗ Δ[1]) ⊗ Δ[1] ⟶ (stage j m).X (n + 1) where
  app k := ↾fun p => ⟨ofTuple (squareTuple j (tuple p.1.1.1) p.1.2 p.2),
    staged_squareTuple (f := tuple p.1.1.1) p.1.1.2 p.1.2 p.2⟩
  naturality k l θ := by
    ext ⟨⟨x, t⟩, e⟩
    refine Subtype.ext ?_
    change ofTuple (squareTuple j
      (tuple ((deloopingLevel (representableGamma (m : ℕ)) n).map θ x.1))
      ((Δ[1] : SSet.{0}).map θ t) ((Δ[1] : SSet.{0}).map θ e)) =
        (deloopingLevel (representableGamma (m : ℕ)) (n + 1)).map θ
          (ofTuple (squareTuple j (tuple x.1) t e))
    rw [tuple_map, ← squareTuple_map]
    rfl

/-- A simplex of a stage lies in the next when its tuple does. -/
theorem mem_range_stageStep {j : ℕ} (x : ((stage j m).X n).obj k)
    (hx : Staged (j + 1) (tuple x.1)) :
    x ∈ (SSet.Subcomplex.range ((stageStep j m).app n)).obj k :=
  ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩

/-- The squares satisfy the conditions. -/
theorem squaresInto (j m : ℕ) : SquaresInto (stageStep j m) (squares j m) where
  top n k x e := by
    refine Subtype.ext ((congrArg ofTuple ?_).trans (ofTuple_tuple _))
    change squareTuple j (tuple x.1) (intervalEnd 1 k) e =
      tuple (((representableSpectrum (m : ℕ)).σ n).app k (x.1, e))
    rw [tuple_σ, squareTuple, intervalMin_one_left, piecewise_self]
  bottom n k x e := mem_range_stageStep _ (staged_squareTuple_bottom x.2 e)
  side n k x t e he := mem_range_stageStep _ (staged_squareTuple_side _ t he)
  image n k x t e hx := by
    obtain ⟨y, rfl⟩ := hx
    exact mem_range_stageStep _ (staged_squareTuple (f := tuple y.1) y.2 t e)

variable {K : SSet.Spectrum.{0}} (hK : ∀ n, SSet.KanComplex (K.X n))
  (hΩ : ∀ n, IsWeakEquivalence (K.adjointStructureMap n))

include hK hΩ in
/-- Restriction to every stage is a weak equivalence. -/
theorem isWeakEquivalence_restriction_stageι (j m : ℕ) :
    IsWeakEquivalence (restriction (stageι j m) K) := by
  induction j with
  | zero =>
    refine isWeakEquivalence_restriction _ (fun n => ?_) hK
    have : ∀ k, IsIso (((stageι 0 m).app n).app k) := fun k => (isIso_iff_bijective _).2
      ⟨fun x y h => Subtype.ext h, fun x => ⟨⟨x, staged_zero _⟩, rfl⟩⟩
    have := NatIso.isIso_of_isIso_app ((stageι 0 m).app n)
    exact isWeakEquivalence_of_isIso _
  | succ j ih =>
    have h : stageι (j + 1) m = stageStep j m ≫ stageι j m := rfl
    rw [h, restriction_comp]
    exact ih.comp (isWeakEquivalence_restriction_of_squares _
      (fun n => inferInstanceAs (Mono (SSet.Subcomplex.homOfLE
        (show stageLevel (j + 1) m n ≤ stageLevel j m n from fun _ _ hx => Staged.of_succ hx))))
      _ (squaresInto j m) hK hΩ)

/-- The value of one copy at a point. -/
theorem segalMorphism_comp_apply (β : Fin m) {r : ℕ} (g : @Quiver.Hom SegalGamma _ (1 : ℕ) (r : ℕ))
    (q : Fin (m + 1)) :
    ((SegalGamma.segalMorphism m β ≫ g).hom.toFun q : Fin (r + 1)) =
      if q.val = β.val + 1 then g.hom.toFun (1 : Fin 2) else 0 := by
  change g.hom.toFun (if q.val = β.succ.val then (1 : Fin 2) else 0 : Fin 2) = _
  rw [Fin.val_succ]
  split_ifs
  · rfl
  · exact g.hom.map_point

/-- Every tuple of a copy is in the last stage. -/
theorem staged_segalMorphism_comp (β : Fin m) {r : ℕ}
    (g : @Quiver.Hom SegalGamma _ (1 : ℕ) (r : ℕ)) :
    Staged m (SegalGamma.segalMorphism m β ≫ g) := by
  intro p q hp hq hpq
  rw [segalMorphism_comp_apply] at hp hq
  split_ifs at hp hq with h₁ h₂
  · exact absurd (Fin.ext (h₁.trans h₂.symm)) hpq
  all_goals simp_all

/-- The wedge map into the last stage. -/
def wedgeLift (m : ℕ) : deloopingSpectrumSSet (representableCopies m) ⟶ stage m m :=
  SSet.Spectrum.Hom.mk
    (fun n => SSet.Subcomplex.lift ((segalWedgeMap m).app n) (by
      rintro k _ ⟨⟨_ | ⟨β, g⟩⟩, rfl⟩
      · exact staged_constantHom m m _
      · exact staged_segalMorphism_comp β g))
    (fun n => by ext k p; exact Subtype.ext (hom_base_apply (segalWedgeMap m) n k))
    (fun n => by ext k ⟨x, e⟩; exact Subtype.ext (hom_σ_apply (segalWedgeMap m) n k x e))

/-- A copy of a constant map is the base point. -/
theorem mk_copy_eq_base (β : Fin m) (g : @Quiver.Hom SegalGamma _ (1 : ℕ) ((sphereIndex n).obj k))
    (hg : (g.hom.toFun (1 : Fin 2) : Fin _) = 0) :
    (Quot.mk _ (some (β, g)) : (deloopingLevel (representableCopies m) n).obj k) =
      Quot.mk _ none :=
  Quot.sound ⟨rfl, (β, InducedCategory.homMk { toFun := fun _ => 0, map_point := rfl }),
    congrArg some (Prod.ext rfl (SegalGamma.hom_ext fun q => by
      fin_cases q
      · exact g.hom.map_point
      · exact hg))⟩

/-- The wedge map is bijective onto the last stage. -/
theorem bijective_wedgeLift (m n : ℕ) (k : SimplexCategoryᵒᵖ) :
    Function.Bijective (((wedgeLift m).app n).app k) := by
  have htuple : ∀ β g, tuple ((((wedgeLift m).app n).app k) (Quot.mk _ (some (β, g)))).1 =
      SegalGamma.segalMorphism m β ≫ g := fun _ _ => rfl
  have hnone : tuple ((((wedgeLift m).app n).app k) (Quot.mk _ none)).1 = constantHom m _ := rfl
  have hzero : ∀ β g, SegalGamma.segalMorphism m β ≫ g =
      constantHom m ((sphereIndex n).obj k) → (g.hom.toFun (1 : Fin 2) : Fin _) = 0 :=
    fun β g h => by
      have h' := segalMorphism_comp_apply β g β.succ
      rw [h, if_pos (Fin.val_succ β)] at h'
      exact h'.symm
  constructor
  · intro a b h
    have h' := congrArg (fun x => tuple (Subtype.val x)) h
    obtain ⟨_ | ⟨β, g⟩⟩ := a <;> obtain ⟨_ | ⟨γ, g'⟩⟩ := b
    · rfl
    · exact (mk_copy_eq_base γ g' (hzero γ g' ((htuple γ g').symm.trans h'.symm))).symm
    · exact mk_copy_eq_base β g (hzero β g ((htuple β g).symm.trans h'))
    · replace h' : SegalGamma.segalMorphism m β ≫ g = SegalGamma.segalMorphism m γ ≫ g' := h'
      by_cases hg : (g.hom.toFun (1 : Fin 2) : Fin _) = 0
      · refine (mk_copy_eq_base β g hg).trans (mk_copy_eq_base γ g' ?_).symm
        have h₁ := segalMorphism_comp_apply γ g' γ.succ
        rw [← h', segalMorphism_comp_apply, if_pos (Fin.val_succ γ)] at h₁
        split_ifs at h₁ with h₂
        · exact h₁.symm.trans hg
        · exact h₁.symm
      · have h₁ := segalMorphism_comp_apply β g β.succ
        rw [h', segalMorphism_comp_apply, if_pos (Fin.val_succ β)] at h₁
        split_ifs at h₁ with h₂
        · obtain rfl : β = γ := Fin.ext (by simpa using h₂)
          refine congrArg (fun c => Quot.mk _ (some (β, c))) (SegalGamma.hom_ext fun q => ?_)
          fin_cases q
          · exact g.hom.map_point.trans g'.hom.map_point.symm
          · exact h₁.symm
        · exact absurd h₁.symm hg
  · rintro ⟨x, hx⟩
    by_cases hp : ∃ p : Fin (m + 1), ((tuple x).hom.toFun p : Fin _) ≠ 0
    · obtain ⟨p, hp⟩ := hp
      have hp0 : p.val ≠ 0 := fun h => hp (by
        rw [show p = 0 from Fin.ext h]; exact toFun_zero _)
      refine ⟨Quot.mk _ (some (⟨p.val - 1, by omega⟩, InducedCategory.homMk
        { toFun := fun q : Fin 2 => if q = 1 then (tuple x).hom.toFun p else
            (tuple x).hom.toFun (0 : Fin (m + 1))
          map_point := (if_neg (show ¬(0 : Fin 2) = 1 by decide)).trans (toFun_zero _) })),
        Subtype.ext ?_⟩
      refine (ofTuple_tuple _).symm.trans ((congrArg ofTuple ?_).trans (ofTuple_tuple x))
      refine (htuple _ _).trans (SegalGamma.hom_ext fun q => ?_)
      rw [segalMorphism_comp_apply]
      by_cases hq : q.val = p.val
      · rw [if_pos (show q.val = p.val - 1 + 1 by omega), show q = p from Fin.ext hq]
        change (if (1 : Fin 2) = 1 then (tuple x).hom.toFun p else
          (tuple x).hom.toFun (0 : Fin (m + 1))) = _
        exact if_pos rfl
      · rw [if_neg (show ¬q.val = p.val - 1 + 1 by omega)]
        by_contra hne
        have := hx q p (Ne.symm hne) hp fun h => hq (congrArg Fin.val h)
        exact absurd this.2 (by omega)
    · push Not at hp
      exact ⟨Quot.mk _ none, Subtype.ext ((ofTuple_tuple _).symm.trans
        ((congrArg ofTuple (hnone.trans (SegalGamma.hom_ext fun q => (hp q).symm))).trans
            (ofTuple_tuple x)))⟩

end WedgeProduct

open WedgeProduct

/-- **Restriction to the wedge of copies is a weak equivalence** of the spaces of maps out of the
spectrum of maps out of `⟨m⟩` into an Ω-spectrum of Kan complexes. -/
theorem isWeakEquivalence_restriction_segalWedgeMap {K : SSet.Spectrum.{0}}
    (hK : ∀ n, SSet.KanComplex (K.X n)) (hΩ : ∀ n, IsWeakEquivalence (K.adjointStructureMap n))
    (m : ℕ) : IsWeakEquivalence (coherentMapsSpace.restriction (segalWedgeMap m) K) := by
  have h : segalWedgeMap m = wedgeLift m ≫ stageι m m := rfl
  rw [h, restriction_comp]
  refine (isWeakEquivalence_restriction_stageι hK hΩ m m).comp
    (isWeakEquivalence_restriction _ (fun n => ?_) hK)
  have : ∀ k, IsIso (((wedgeLift m).app n).app k) := fun k =>
    (isIso_iff_bijective _).2 (bijective_wedgeLift m n k)
  have := NatIso.isIso_of_isIso_app ((wedgeLift m).app n)
  exact isWeakEquivalence_of_isIso _

end CobordismProgram
