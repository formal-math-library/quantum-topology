import Canon.Lemmas.Bordism.Higher.GammaSegal
import Canon.Lemmas.AdditionalLemmas.PBordSegal.KanReplacement

/-!
# Tuples of disjoint bordisms

In `ℝ^∞` there is room to make finitely many bordisms disjoint, and bordisms may be moved to common
intervals. So the tuples of disjoint bordisms with common intervals are, up to weak equivalence, all
tuples of bordisms.

## Main results

* `AdditionalLemmas.PBordSegal.isWeakEquivalence_pi_lift_entry`: a tuple is given by its entries.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Limits Set

namespace AdditionalLemmas.PBordSegal

variable {r n d l m : ℕ} {k : Fin d → ℕ}

section Straighten

variable {τ : ExtSimplex l → ℝ} (hτ : ExtSimplex.IsSmooth τ) (I F : ∀ j, IntSimplex (k j) l)
  (hF : ∀ j, IsSeparated (F j))

/-- The total space of a family that is moved to the intervals `F`. -/
def straightenSet (M : Set (TotalInf d l)) : Set (TotalInf d l) :=
  {x | x.2 ∈ boxFamily (fun j => moving hτ (I j) (F j)) ∧
    (x.1, (fun j => height hτ (I j) (F j) (x.2.1 j) x.2.2), x.2.2) ∈ M}

include hF in
/-- The set is the total space of a family with the moved intervals. -/
theorem exists_straighten (σ : PBordSimplex r n d k l) :
    ∃ ρ : PBordSimplex r n d k l, ρ.I = (fun j => moving hτ (σ.I j) (F j)) ∧
      Total.toInf '' ρ.M = straightenSet hτ σ.I F (Total.toInf '' σ.M) := by
  obtain _ | d := d
  · refine ⟨σ, funext fun j => j.elim0, Set.ext fun x => ?_⟩
    have hx : (x.1, (fun j : Fin 0 => height hτ (σ.I j) (F j) (x.2.1 j) x.2.2), x.2.2) = x :=
      Prod.ext rfl (Prod.ext (funext fun j => j.elim0) rfl)
    exact ⟨fun h => ⟨fun j => j.elim0, hx.symm ▸ h⟩, fun h => hx ▸ h.2⟩
  · refine ⟨straighten hτ 0 hF σ, rfl, Set.ext fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨y, ⟨h, hy⟩, rfl⟩
      exact ⟨h, _, hy, rfl⟩
    · rintro ⟨h, z, hz, hzx⟩
      have e : z = (z.1, (fun j => height hτ (σ.I j) (F j) (x.2.1 j) x.2.2), x.2.2) :=
        Prod.ext rfl (congrArg Prod.snd hzx :)
      exact ⟨(z.1, x.2), ⟨h, e ▸ hz⟩, Prod.ext (congrArg Prod.fst hzx :) rfl⟩

/-- A tuple of disjoint bordisms that is moved to the intervals `F`. -/
noncomputable def straightenTuple (p : StablePBordTuple n d m k l) : StablePBordTuple n d m k l :=
  ⟨(fun j => moving hτ (p.1.1 j) (F j), fun β => straightenSet hτ p.1.1 F (p.1.2 β)), by
    obtain ⟨⟨r, hr⟩, hdisj⟩ := p.2
    refine ⟨⟨r, fun β => ?_⟩, fun β β' h => disjoint_left.2 fun x hx hx' =>
      disjoint_left.1 (hdisj h) hx.2 hx'.2⟩
    obtain ⟨σ, hI, hM⟩ := hr β
    obtain ⟨ρ, h₁, h₂⟩ := exists_straighten hτ F hF σ
    exact ⟨ρ, by rw [h₁, hI], by rw [h₂, hI, hM]⟩⟩

/-- The move of tuples is natural in the parameters. -/
theorem spatial_straightenTuple {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1))
    {F' : ∀ j, IntSimplex (k j) l'} (hF' : ∀ j, IsSeparated (F' j))
    (h : (fun j => (F j).spatial f) = F') (p : StablePBordTuple n d m k l) :
    (straightenTuple hτ F hF p).spatial f =
      straightenTuple (hτ.comp_map f) F' hF' (p.spatial f) := by
  subst h
  rfl

/-- The move begins with the given intervals. -/
theorem moving_zero {k : ℕ} (I J : IntSimplex k l) :
    moving (ExtSimplex.isSmooth_const 0) I J = I :=
  IntSimplex.ext
    (funext fun c => funext fun s => by
      simp [moving, mix, Real.smoothTransition.zero_of_nonpos])
    (funext fun c => funext fun s => by
      simp [moving, mix, Real.smoothTransition.zero_of_nonpos])

/-- The move begins with the given total space. -/
theorem straightenSet_zero {σ : PBordSimplex r n d k l} (hI : σ.I = I) {M : Set (TotalInf d l)}
    (hM : Total.toInf '' σ.M = M) : straightenSet (ExtSimplex.isSmooth_const 0) I F M = M := by
  have e : ∀ j x s, height (ExtSimplex.isSmooth_const 0) (I j) (F j) x s = x := fun j x s => by
    simp [height, Real.smoothTransition.zero_of_nonpos]
  simp only [straightenSet, moving_zero, e]
  subst hI hM
  refine Set.ext fun x => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨y, hy, rfl⟩ := h
  exact σ.subset_box y hy

/-- The move begins with the given tuple. -/
theorem straightenTuple_zero (p : StablePBordTuple n d m k l) :
    straightenTuple (ExtSimplex.isSmooth_const 0) F hF p = p := by
  obtain ⟨r, hr⟩ := p.2.1
  refine Subtype.ext (Prod.ext (funext fun j => moving_zero _ _) (funext fun β => ?_))
  obtain ⟨σ, hI, hM⟩ := hr β
  exact straightenSet_zero _ _ hI hM

end Straighten

/-- Making bordisms disjoint is natural in the parameters. -/
theorem spatial_spreadTuple {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1)) {I : ∀ i, IntSimplex (k i) l}
    {q : Fin m → StablePBordSimplex n d k l} (hq : ∀ β, (q β).1.1 = I) :
    (PBordGamma.spreadTuple I q hq).spatial f = PBordGamma.spreadTuple (fun i => (I i).spatial f)
      (fun β => (q β).spatial f) fun β => congrArg (fun I i => (I i).spatial f) (hq β) :=
  Subtype.ext (Prod.ext rfl (funext fun _ => preimage_map_shiftSet f _ _ _))

/-- The disjoint bordisms depend on the bordisms alone. -/
theorem spreadTuple_congr {I I' : ∀ i, IntSimplex (k i) l}
    {q q' : Fin m → StablePBordSimplex n d k l} {hq : ∀ β, (q β).1.1 = I}
    {hq' : ∀ β, (q' β).1.1 = I'} (hI : I = I') (h : q = q') :
    PBordGamma.spreadTuple I q hq = PBordGamma.spreadTuple I' q' hq' := by
  subst hI h
  rfl

section Map

variable (K : (Fin d → SimplexCategory)ᵒᵖ) (J : ∀ j, IntSimplex (K.unop j).len 0)
  (hJ : ∀ j, IsSeparated (J j))

/-- The move of tuples to the fixed intervals `J`. -/
noncomputable def straightenTupleMap (m : ℕ) :
    ((PBordGamma n d).obj m).obj K ⟶ ((PBordGamma n d).obj m).obj K where
  app L := TypeCat.ofHom fun p => straightenTuple (ExtSimplex.isSmooth_const 1) _
    (fun j => (hJ j).spatial fun _ => 0) p
  naturality L L' f := by
    ext p : 3
    exact (spatial_straightenTuple (ExtSimplex.isSmooth_const 1) _
      (fun j => (hJ j).spatial fun _ => 0) f.unop.toOrderHom (fun j => (hJ j).spatial fun _ => 0)
      (funext fun j => ((J j).spatial_comp _ _).symm) p).symm

/-- The move of tuples is a homotopy. -/
theorem mk_straightenTupleMap (m : ℕ) :
    HomotopyClass.mk (straightenTupleMap (n := n) K J hJ m) = HomotopyClass.mk (𝟙 _) :=
  (mk_eq_mk_of_smooth (A := ((PBordGamma n d).obj m).obj K) (B := ((PBordGamma n d).obj m).obj K)
    (fun p _ hτ => straightenTuple hτ _ (fun j => (hJ j).spatial fun _ => 0) p)
    (fun f p _ hτ => spatial_straightenTuple hτ _ _ f.unop.toOrderHom _
      (funext fun j => ((J j).spatial_comp _ _).symm) p)
    (fun p => straightenTuple_zero _ _ p) fun _ => rfl).symm

/-- The move of the bordisms in `ℝ^∞` to the fixed intervals `J`. -/
noncomputable def straightenMap : (PBord n d).obj K ⟶ (PBord n d).obj K :=
  PBordGamma.single K ≫ straightenTupleMap K J hJ 1 ≫ PBordGamma.entry 0 K

/-- The move of bordisms is a homotopy. -/
theorem mk_straightenMap :
    HomotopyClass.mk (straightenMap (n := n) K J hJ) = HomotopyClass.mk (𝟙 _) :=
  HomotopyClass.mk_comp_congr_right (PBordGamma.single K)
    (HomotopyClass.mk_comp_congr_left (mk_straightenTupleMap K J hJ 1) (PBordGamma.entry 0 K))

/-- The entry `β` of a list of bordisms, moved to the intervals `J`. -/
noncomputable def straightenEntry {m : ℕ} {L : SimplexCategoryᵒᵖ}
    (p : (∏ᶜ fun _ : Fin m => (PBord n d).obj K).obj L) (β : Fin m) :
    StablePBordSimplex n d (fun i => (K.unop i).len) L.unop.len :=
  (Pi.π (fun _ : Fin m => (PBord n d).obj K) β ≫ straightenMap K J hJ).app L p

/-- The moved entries have the intervals `J`. -/
theorem intervals_straightenEntry {m : ℕ} {L : SimplexCategoryᵒᵖ}
    (p : (∏ᶜ fun _ : Fin m => (PBord n d).obj K).obj L) (β : Fin m) :
    (straightenEntry K J hJ p β).1.1 = fun j => (J j).spatial fun _ => 0 :=
  funext fun _ => moving_one _ _

/-- The moved entries are natural in the parameters. -/
theorem straightenEntry_map {m : ℕ} {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (p : (∏ᶜ fun _ : Fin m => (PBord n d).obj K).obj L) (β : Fin m) :
    straightenEntry K J hJ ((∏ᶜ fun _ : Fin m => (PBord n d).obj K).map f p) β =
      ((PBord n d).obj K).map f (straightenEntry K J hJ p β) := by
  unfold straightenEntry
  exact (NatTrans.naturality_apply (Pi.π (fun _ : Fin m => (PBord n d).obj K) β ≫
    straightenMap K J hJ) f p :)

/-- Finitely many bordisms are moved to common intervals and made disjoint. -/
noncomputable def spreadMap (m : ℕ) :
    (∏ᶜ fun _ : Fin m => (PBord n d).obj K) ⟶ ((PBordGamma n d).obj m).obj K where
  app L := TypeCat.ofHom fun p => PBordGamma.spreadTuple _ (straightenEntry K J hJ p)
    (intervals_straightenEntry K J hJ p)
  naturality L L' f := by
    ext p : 3
    refine (spreadTuple_congr (hq := intervals_straightenEntry K J hJ _)
      (hq' := fun β => congrArg (fun I i => (I i).spatial f.unop.toOrderHom)
        (intervals_straightenEntry K J hJ p β))
      (funext fun j => (IntSimplex.spatial_comp f.unop.toOrderHom (fun _ => 0) (J j) :))
      (funext (straightenEntry_map K J hJ f p))).trans
        (spatial_spreadTuple f.unop.toOrderHom (intervals_straightenEntry K J hJ p)).symm

/-- The entries of the spread tuple are the shifts of the moved bordisms. -/
theorem spreadMap_entry (β : Fin m) :
    spreadMap (n := n) K J hJ m ≫ PBordGamma.entry β K =
      Pi.π _ β ≫ straightenMap K J hJ ≫ PBord.shiftEnd K (β : ℕ) := by
  ext L p : 4
  exact PBord.ext (intervals_straightenEntry K J hJ p β).symm
    (PBord.total_shiftEnd K _ (straightenEntry K J hJ p β)).symm

/-- The spread tuple of the entries of a tuple is the shift of the moved tuple. -/
theorem pi_lift_entry_spreadMap :
    (Pi.lift fun β : Fin m => PBordGamma.entry (n := n) β K) ≫ spreadMap K J hJ m =
      straightenTupleMap K J hJ m ≫ SSet.ι₁ ≫ PBordGamma.shiftHomotopy K := by
  ext L p : 4
  refine Subtype.ext (Prod.ext (funext fun j => (moving_one _ _).symm) (funext fun β => ?_))
  have h : (Pi.lift fun β : Fin m => PBordGamma.entry (n := n) β K) ≫
      Pi.π (fun _ : Fin m => (PBord n d).obj K) β ≫ straightenMap K J hJ =
        PBordGamma.entry β K ≫ straightenMap K J hJ := by
    rw [← Category.assoc, Pi.lift_π]
  exact congrArg₂ (fun w M => shiftSet w (β : ℕ) M) (funext fun _ => Nat.cast_one.symm)
    (congrArg (fun g => (g.app L p).1.2) h)

end Map

/-- The map from the space of `m`-tuples of disjoint bordisms to the `m`-fold product of the space
of bordisms that lists the entries is a weak homotopy equivalence. -/
theorem isWeakEquivalence_pi_lift_entry (n m : ℕ) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (Pi.lift fun β : Fin m => PBordGamma.entry (n := n) β K) := by
  choose J hJ using fun j => exists_isSeparated (l := 0) (K.unop j).len
  have hs : HomotopyClass.mk (SSet.ι₁ ≫ PBordGamma.shiftHomotopy (n := n) (m := m) K) =
      HomotopyClass.mk (𝟙 _) :=
    (HomotopyClass.mk_eq_of_homotopy
      { h := PBordGamma.shiftHomotopy K
        h₀ := PBordGamma.ι₀_shiftHomotopy K
        h₁ := rfl
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }).symm
  refine isWeakEquivalence_of_homotopyInverse _ (spreadMap K J hJ m) ?_ ?_
  · rw [pi_lift_entry_spreadMap, HomotopyClass.mk_comp_congr_left (mk_straightenTupleMap K J hJ m),
      Category.id_comp, hs]
  · have e : spreadMap (n := n) K J hJ m ≫ (Pi.lift fun β : Fin m => PBordGamma.entry β K) =
        Limits.Pi.map fun β : Fin m => straightenMap K J hJ ≫ PBord.shiftEnd K (β : ℕ) := by
      refine Limits.Pi.hom_ext _ _ fun β => ?_
      simp [spreadMap_entry]
    rw [e, HomotopyClass.mk_pi_map_congr (g := fun _ => 𝟙 _) fun β => ?_, Limits.Pi.map_id]
    rw [HomotopyClass.mk_comp_congr_left (mk_straightenMap K J hJ), Category.id_comp,
      PBord.mk_shiftEnd]

end AdditionalLemmas.PBordSegal
