import Canon.Lemmas.Bordism.Higher.GammaEntry
import Canon.Lemmas.Bordism.Higher.ShiftPath
import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.HigherCat.HomotopyClassComponents
import Canon.Lemmas.HigherCat.PiWeakEquivalence

/-!
# The entries of a tuple of disjoint bordisms

In `ℝ^∞` there is room to make any finitely many bordisms disjoint: the straight paths from the
identity to the shifts with different constants move them into pairwise disjoint ones, and keep
disjoint ones disjoint on the way. For bordisms cut along no direction, where there are no
intervals to agree, this makes the map that sends a tuple of disjoint bordisms to its entries a
homotopy equivalence onto the product of the spaces of bordisms: Proposition 7.2 of Calaque and
Scheimbauer in that case. In every number of directions it shows that bordisms with common
intervals are, up to paths, the entries of one tuple.

## Main definitions

* `HigherBord.PBord.shiftHomotopy K c`, `HigherBord.PBordGamma.shiftHomotopy K`: the motions, as
  maps from cylinders.
* `HigherBord.PBordGamma.spread`: the disjoint tuple of the shifts of bordisms with common
  intervals.

## Main results

* `HigherBord.PBordGamma.map_segalMorphism_app`: the Segal morphisms act by the entries.
* `HigherBord.PBordGamma.isWeakEquivalence_pi_lift_entry`: with no direction, the entries give a
  weak homotopy equivalence to the product.
* `HigherBord.PBordGamma.exists_π₀_entry_eq`: bordisms with common intervals are, up to paths,
  the entries of a tuple.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits HigherCat

namespace HigherBord

variable {n d l m : ℕ} {k : Fin d → ℕ}

/-- Bordisms with the intervals `I`, moved with pairwise different constants, form a tuple of
disjoint bordisms if they are disjoint or if the time of the motion vanishes nowhere. -/
theorem isPBordTuple_shiftSet {I : ∀ i : Fin d, IntSimplex (k i) l}
    {M : Fin m → Set (TotalInf d l)}
    (h : ∀ β, ∃ (r : ℕ) (σ : PBordSimplex r n d k l), σ.I = I ∧ Total.toInf '' σ.M = M β)
    (w : Fin (l + 1) → ℝ)
    (hd : Pairwise (Function.onFun Disjoint M) ∨ ∀ s, ExtSimplex.stepTime w s ≠ 0) :
    IsPBordTuple n I fun β => shiftSet w (β : ℕ) (M β) := by
  choose r σ hI hM using h
  let R := Finset.univ.sup r
  choose τ hτI hτM using fun β =>
    (σ β).exists_toInf_image_eq (Finset.le_sup (Finset.mem_univ β) : r β ≤ R)
  refine ⟨⟨R + 1, fun β => ?_⟩, fun β β' hne => ?_⟩
  · obtain ⟨ρ, hρI, hρM⟩ := (τ β).exists_shiftSet w (β : ℕ)
    exact ⟨ρ, hρI.trans ((hτI β).trans (hI β)), by rw [hρM, hτM, hM]⟩
  · have hc : ((β : ℕ) : ℝ) ≠ ((β' : ℕ) : ℝ) := fun h => hne (Fin.ext (Nat.cast_injective h))
    show Disjoint (shiftSet w _ (M β)) (shiftSet w _ (M β'))
    rw [← hM β, ← hM β', ← hτM β, ← hτM β']
    refine disjoint_shiftSet hc w _ _ (hd.imp_left fun hd => ?_)
    refine Disjoint.of_image (f := Total.toInf) ?_
    rw [hτM, hτM, hM, hM]
    exact hd hne

/-- A family of bordisms moved along the path from the identity of `ℝ^∞` to the shift by `c`, at
the time given by the values `w` at the vertices. -/
noncomputable def StablePBordSimplex.shift (w : Fin (l + 1) → ℝ) (c : ℝ)
    (q : StablePBordSimplex n d k l) : StablePBordSimplex n d k l :=
  ⟨(q.1.1, shiftSet w c q.1.2), by
    obtain ⟨r, σ, hI, hM⟩ := q.2
    obtain ⟨ρ, hρI, hρM⟩ := σ.exists_shiftSet w c
    exact ⟨r + 1, ρ, hρI.trans hI, by rw [hρM, hM]⟩⟩

/-- Moving commutes with the spatial structure maps. -/
theorem StablePBordSimplex.shift_spatial {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1))
    (w : Fin (l + 1) → ℝ) (c : ℝ) (q : StablePBordSimplex n d k l) :
    (q.shift w c).spatial f = (q.spatial f).shift (w ∘ f) c :=
  Subtype.ext (Prod.ext rfl (preimage_map_shiftSet f w c _))

/-- A tuple of disjoint bordisms moved towards shifts by pairwise different constants. -/
noncomputable def StablePBordTuple.shift (w : Fin (l + 1) → ℝ)
    (p : StablePBordTuple n d m k l) : StablePBordTuple n d m k l :=
  ⟨(p.1.1, fun β => shiftSet w (β : ℕ) (p.1.2 β)),
    isPBordTuple_shiftSet (fun β => by
      obtain ⟨r, hr⟩ := p.2.1
      exact ⟨r, hr β⟩) w (Or.inl p.2.2)⟩

/-- Moving tuples commutes with the spatial structure maps. -/
theorem StablePBordTuple.shift_spatial {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1))
    (w : Fin (l + 1) → ℝ) (p : StablePBordTuple n d m k l) :
    (p.shift w).spatial f = (p.spatial f).shift (w ∘ f) :=
  Subtype.ext (Prod.ext rfl (funext fun _ => preimage_map_shiftSet f w _ _))

/-- The weights at the vertices of a simplex of the interval. -/
private def intervalWeight {L : SimplexCategoryᵒᵖ} (a : (Δ[1] : SSet.{0}).obj L) :
    Fin (L.unop.len + 1) → ℝ :=
  fun j => (((SSet.stdSimplex.objEquiv a).toOrderHom j : ℕ) : ℝ)

namespace PBord

variable (K : (Fin d → SimplexCategory)ᵒᵖ)

/-- A bordism moved along the path from the identity of `ℝ^∞` to the shift by `c`: a map from the
cylinder on a level of the space of bordisms. -/
noncomputable def shiftHomotopy (c : ℝ) :
    (PBord n d).obj K ⊗ (Δ[1] : SSet.{0}) ⟶ (PBord n d).obj K where
  app L := TypeCat.ofHom fun p => StablePBordSimplex.shift (intervalWeight p.2) c p.1
  naturality L L' f := by
    ext p : 3
    exact (StablePBordSimplex.shift_spatial f.unop.toOrderHom (intervalWeight p.2) c p.1).symm

/-- The motion starts at the identity. -/
theorem ι₀_shiftHomotopy (c : ℝ) : SSet.ι₀ ≫ shiftHomotopy (n := n) K c = 𝟙 _ := by
  ext L p
  refine Subtype.ext (Prod.ext rfl ?_)
  exact (congrArg (fun w => shiftSet w c p.1.2)
    (funext fun _ => Nat.cast_zero : intervalWeight (SSet.ι₀.app L p).2 = fun _ => 0)).trans
      (shiftSet_zero c _)

/-- The shift of a bordism by a constant, as a map of a level of the space of bordisms. -/
noncomputable def shiftEnd (c : ℝ) : (PBord n d).obj K ⟶ (PBord n d).obj K :=
  SSet.ι₁ ≫ shiftHomotopy K c

/-- The total space of a shifted bordism. -/
theorem total_shiftEnd (c : ℝ) {L : SimplexCategoryᵒᵖ} (p : ((PBord n d).obj K).obj L) :
    PBord.total ((shiftEnd K c).app L p) = shiftSet (fun _ => 1) c (PBord.total p) := by
  show shiftSet (intervalWeight (SSet.ι₁.app L p).2) c p.1.2 = _
  rw [show intervalWeight (SSet.ι₁.app L p).2 = fun _ => 1 from funext fun _ => Nat.cast_one]
  rfl

/-- Shifting is homotopic to the identity. -/
theorem mk_shiftEnd (c : ℝ) : HomotopyClass.mk (shiftEnd (n := n) K c) = HomotopyClass.mk (𝟙 _) :=
  (HomotopyClass.mk_eq_of_homotopy
    { h := shiftHomotopy K c
      h₀ := ι₀_shiftHomotopy K c
      h₁ := rfl
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }).symm

/-- A shifted bordism lies in the path component of the bordism. -/
theorem π₀_mk_shiftEnd (c : ℝ) (q : ((PBord n d).obj K) _⦋0⦌) :
    SSet.π₀.mk ((shiftEnd K c).app (op ⦋0⦌) q) = SSet.π₀.mk q :=
  π₀_mk_app_eq_of_mk_eq (mk_shiftEnd K c) q

end PBord

namespace PBordGamma

/-- The Segal morphism `γ_β` sends a tuple to the `1`-tuple of its entry `β`. -/
theorem map_segalMorphism_app (β : Fin m) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    ((PBordGamma n d).map (SegalGamma.segalMorphism m β)).app K = entry β K ≫ single K := by
  ext L p : 4
  refine Subtype.ext (Prod.ext rfl (funext fun j : Fin 1 => ?_))
  obtain rfl : j = 0 := Subsingleton.elim j 0
  show (⋃ β' : Fin m, ⋃ (_ : (SegalGamma.segalMorphism m β).hom.toFun β'.succ = Fin.succ 0),
    p.1.2 β') = p.1.2 β
  ext x
  simp only [Set.mem_iUnion, SegalGamma.segalMorphism, InducedCategory.homMk_hom, exists_prop]
  constructor
  · rintro ⟨β', h, hx⟩
    by_cases hb : β' = β
    · exact hb ▸ hx
    · simp [Fin.val_inj, hb] at h
  · exact fun hx => ⟨β, by simp, hx⟩

/-- The first entry of a `1`-tuple, as a `1`-tuple, is the tuple. -/
theorem entry_single (K : (Fin d → SimplexCategory)ᵒᵖ) :
    entry (n := n) (0 : Fin 1) K ≫ single K = 𝟙 _ := by
  ext L p : 4
  refine Subtype.ext (Prod.ext rfl (funext fun j : Fin 1 => ?_))
  obtain rfl : j = 0 := Subsingleton.elim j 0
  rfl

/-- Bordisms with common intervals, shifted by pairwise different constants, as a tuple of
disjoint bordisms. -/
noncomputable def spreadTuple (I : ∀ i : Fin d, IntSimplex (k i) l)
    (q : Fin m → StablePBordSimplex n d k l) (hq : ∀ β, (q β).1.1 = I) :
    StablePBordTuple n d m k l :=
  ⟨(I, fun β => shiftSet (fun _ => 1) (β : ℕ) (q β).1.2),
    isPBordTuple_shiftSet (fun β => by
      obtain ⟨r, σ, hI, hM⟩ := (q β).2
      exact ⟨r, σ, hI.trans (hq β), hM⟩) _
      (Or.inr fun s => by rw [ExtSimplex.stepTime_one]; exact one_ne_zero)⟩

/-- Vertices of the space of bordisms with common intervals lie, each, in the path component of
an entry of one tuple of disjoint bordisms. -/
theorem exists_π₀_entry_eq (K : (Fin d → SimplexCategory)ᵒᵖ)
    (I : ∀ i : Fin d, IntSimplex (K.unop i).len 0) (q : Fin m → ((PBord n d).obj K) _⦋0⦌)
    (hq : ∀ β, PBord.intervals (q β) = I) :
    ∃ x : (((PBordGamma n d).obj m).obj K) _⦋0⦌,
      ∀ β, SSet.π₀.mk ((entry β K).app (op ⦋0⦌) x) = SSet.π₀.mk (q β) := by
  refine ⟨spreadTuple I q hq, fun β => ?_⟩
  rw [← PBord.π₀_mk_shiftEnd K (β : ℕ) (q β)]
  exact congrArg SSet.π₀.mk
    (PBord.ext (hq β).symm (PBord.total_shiftEnd K _ (q β)).symm)

/-- The motion of a tuple of disjoint bordisms towards pairwise far apart shifts: a map from the
cylinder on a level of the space of tuples. -/
noncomputable def shiftHomotopy (K : (Fin d → SimplexCategory)ᵒᵖ) :
    ((PBordGamma n d).obj m).obj K ⊗ (Δ[1] : SSet.{0}) ⟶ ((PBordGamma n d).obj m).obj K where
  app L := TypeCat.ofHom fun p => StablePBordTuple.shift (intervalWeight p.2) p.1
  naturality L L' f := by
    ext p : 3
    exact (StablePBordTuple.shift_spatial f.unop.toOrderHom (intervalWeight p.2) p.1).symm

/-- The motion of tuples starts at the identity. -/
theorem ι₀_shiftHomotopy (K : (Fin d → SimplexCategory)ᵒᵖ) :
    SSet.ι₀ ≫ shiftHomotopy (n := n) (m := m) K = 𝟙 _ := by
  ext L p
  refine Subtype.ext (Prod.ext rfl (funext fun β => ?_))
  exact (congrArg (fun w => shiftSet w _ (p.1.2 β))
    (funext fun _ => Nat.cast_zero : intervalWeight (SSet.ι₀.app L p).2 = fun _ => 0)).trans
      (shiftSet_zero _ _)

/-- The component `β` of a simplex of a power of a level of the space of bordisms. -/
private noncomputable def component (K : (Fin d → SimplexCategory)ᵒᵖ) {L : SimplexCategoryᵒᵖ}
    (p : (∏ᶜ fun _ : Fin m => (PBord n d).obj K).obj L) (β : Fin m) :
    StablePBordSimplex n d (fun i => (K.unop i).len) L.unop.len :=
  (Pi.π (fun _ : Fin m => (PBord n d).obj K) β).app L p

private theorem component_map (K : (Fin d → SimplexCategory)ᵒᵖ) {L L' : SimplexCategoryᵒᵖ}
    (f : L ⟶ L') (p : (∏ᶜ fun _ : Fin m => (PBord n d).obj K).obj L) (β : Fin m) :
    component K ((∏ᶜ fun _ : Fin m => (PBord n d).obj K).map f p) β =
      StablePBordSimplex.spatial f.unop.toOrderHom (component K p β) :=
  NatTrans.naturality_apply (Pi.π (fun _ : Fin m => (PBord n d).obj K) β) f p

private theorem spreadTuple_spatial {l' : ℕ} {k : Fin 0 → ℕ} (f : Fin (l' + 1) → Fin (l + 1))
    (q : Fin m → StablePBordSimplex n 0 k l) :
    (spreadTuple (fun i => i.elim0) q fun _ => funext fun i => i.elim0).spatial f =
      spreadTuple (fun i => i.elim0) (fun β => (q β).spatial f)
        (fun _ => funext fun i => i.elim0) :=
  Subtype.ext (Prod.ext (funext fun i => i.elim0)
    (funext fun _ => preimage_map_shiftSet f _ _ _))

/-- With no direction, bordisms have no intervals to agree, and shifting makes a disjoint tuple
of any finitely many of them. -/
noncomputable def spread (K : (Fin 0 → SimplexCategory)ᵒᵖ) :
    (∏ᶜ fun _ : Fin m => (PBord n 0).obj K) ⟶ ((PBordGamma n 0).obj m).obj K where
  app L := TypeCat.ofHom fun p =>
    spreadTuple (fun i => i.elim0) (component K p) fun _ => funext fun i => i.elim0
  naturality L L' f := by
    ext p : 3
    have h : component K ((∏ᶜ fun _ : Fin m => (PBord n 0).obj K).map f p) = fun β =>
        StablePBordSimplex.spatial f.unop.toOrderHom (component K p β) :=
      funext (component_map K f p)
    simp only [TypeCat.Fun.toFun_apply, types_comp_apply]
    refine Eq.trans ?_ (spreadTuple_spatial f.unop.toOrderHom (component K p)).symm
    exact Subtype.ext (Prod.ext rfl
      (congrArg (fun q β => shiftSet (fun _ => 1) ((β : Fin m) : ℕ) (q β).1.2) h))

/-- The entries of a spread family of bordisms are their shifts. -/
theorem spread_entry (K : (Fin 0 → SimplexCategory)ᵒᵖ) (β : Fin m) :
    spread (n := n) K ≫ entry β K = Pi.π _ β ≫ PBord.shiftEnd K (β : ℕ) := by
  ext L p : 4
  refine PBord.ext (funext fun i => i.elim0) ?_
  exact (PBord.total_shiftEnd K _ _).symm

/-- A spread tuple of entries is the end of the motion of the tuple. -/
theorem pi_lift_entry_spread (K : (Fin 0 → SimplexCategory)ᵒᵖ) :
    (Pi.lift fun β : Fin m => entry (n := n) β K) ≫ spread K = SSet.ι₁ ≫ shiftHomotopy K := by
  ext L p : 4
  refine Subtype.ext (Prod.ext (funext fun i => i.elim0) (funext fun β => ?_))
  show shiftSet _ _ ((Pi.π (fun _ : Fin m => (PBord n 0).obj K) β).app L
    ((Pi.lift fun β : Fin m => entry (n := n) β K).app L p)).1.2 =
      shiftSet (intervalWeight (SSet.ι₁.app L p).2) _ (p.1.2 β)
  rw [show intervalWeight (SSet.ι₁.app L p).2 = fun _ => 1 from funext fun _ => Nat.cast_one]
  have h := congrArg (fun g => g.app L p)
    (Pi.lift_π (fun β : Fin m => entry (n := n) β K) β)
  exact congrArg (fun q => shiftSet (fun _ => 1) ((β : ℕ) : ℝ) q.1.2) h

/-- Cut along no direction, the map from the space of `m`-tuples of disjoint bordisms to the
`m`-fold product of the space of bordisms that lists the entries is a weak homotopy
equivalence. -/
theorem isWeakEquivalence_pi_lift_entry (n m : ℕ) (K : (Fin 0 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (Pi.lift fun β : Fin m => entry (n := n) β K) := by
  refine isWeakEquivalence_of_homotopyInverse _ (spread K) ?_ ?_
  · rw [pi_lift_entry_spread]
    exact (HomotopyClass.mk_eq_of_homotopy
      { h := shiftHomotopy K
        h₀ := ι₀_shiftHomotopy K
        h₁ := rfl
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }).symm
  · have e : spread (n := n) K ≫ (Pi.lift fun β : Fin m => entry β K) =
        Limits.Pi.map fun β : Fin m => PBord.shiftEnd K (β : ℕ) := by
      refine Limits.Pi.hom_ext _ _ fun β => ?_
      simp [spread_entry]
    rw [e, HomotopyClass.mk_pi_map_congr (g := fun _ => 𝟙 _) fun β => PBord.mk_shiftEnd K _,
      Limits.Pi.map_id]

end PBordGamma

end HigherBord
