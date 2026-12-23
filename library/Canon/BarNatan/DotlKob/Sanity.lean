import Canon.BarNatan.DotlKob
import Canon.BarNatan.DottedShifted
import Canon.Lemmas.BarNatan.DottedFourTu
import Canon.Lemmas.BarNatan.DottedFunctor
import Canon.Lemmas.BarNatan.DottedLocal
import Canon.Lemmas.BarNatan.DottedUngradedMorphism

/-!
# Tests for formal complexes regarded over `Cob³•/l`

* The smoothings and their degrees are kept; the complex of the Khovanov bracket is the one under
  the Khovanov complex over dotted cobordisms, with the shifts forgotten.
* It factors through Kob: a formal complex read in Kob and then over dotted cobordisms is the
  complex read at once.
* An example: a closed sphere as differential vanishes, a closed torus becomes twice the identity,
  which is neither its negative nor zero over the rational numbers, and vanishes in
  characteristic two.
-/

namespace BarNatan

namespace DotlKobSanity

open CategoryTheory

/-! ### Fixtures: a closed surface as the differential of a two-term complex -/

/-- The smoothing without boundary points made of `n` loops. -/
def loops (n : ℕ) : Smoothing 0 :=
  ⟨fun i => i, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, Fin n⟩

/-- The closed connected surface of genus `g`, as a cobordism from the empty smoothing to
itself. -/
def closedSurface (g : ℕ) : Cobordism (loops 0) (loops 0) := (Cobordism.id (loops 0)).addClosed g

/-- The formal direct sum with the smoothing `O` as its only summand in the degrees `0` and `1`,
and without summands in the other degrees. -/
noncomputable def twoTermX {k : ℕ} (O : Smoothing k) (i : ℤ) : Mat_ (Free ℤ (Cob3 k)) :=
  ⟨Fin (if i = 0 ∨ i = 1 then 1 else 0), fun _ => Cob3.freeOf O⟩

/-- The formal complex with the smoothing `O` in the degrees `0` and `1` and nothing in the other
degrees, whose differential from the degree `0` to the degree `1` is the formal combination of
cobordisms `c`. -/
noncomputable def twoTerm {k : ℕ} (O : Smoothing k) (c : Cob3.freeOf O ⟶ Cob3.freeOf O) :
    Kom (Mat_ (Free ℤ (Cob3 k))) :=
  ⟨{ X := twoTermX O
     d := fun i j => (fun _ _ => if i + 1 = j then c else 0 : twoTermX O i ⟶ twoTermX O j)
     shape := fun i j h => by
       ext a b
       exact if_neg h
     d_comp_d' := fun i j l hij hjl => by
       ext a b
       have ha : a.val < if i = 0 ∨ i = 1 then 1 else 0 := a.isLt
       have hb : b.val < if l = 0 ∨ l = 1 then 1 else 0 := b.isLt
       have h1 : i + 1 = j := hij
       have h2 : j + 1 = l := hjl
       by_cases h : i = 0 ∨ i = 1
       · exact absurd (hb.trans_eq (if_neg (by omega))) (Nat.not_lt_zero _)
       · exact absurd (ha.trans_eq (if_neg h)) (Nat.not_lt_zero _) },
    0, 1, fun i hi => by
      have : IsEmpty (twoTermX O i).ι := by
        change IsEmpty (Fin (if i = 0 ∨ i = 1 then 1 else 0))
        rw [if_neg (by omega)]
        infer_instance
      exact ⟨fun _ => ⟨⟨⟨fun a => isEmptyElim a⟩, fun _ => by ext a; exact isEmptyElim a⟩⟩,
        fun _ => ⟨⟨⟨fun _ b => isEmptyElim b⟩, fun _ => by ext _ b; exact isEmptyElim b⟩⟩⟩⟩

variable (R : Type) [CommRing R]

/-- In every degree the summands are those of the complex, with the same smoothings. -/
theorem toKobDotl_smoothing {k : ℕ} (K : Kom (Mat_ (Free ℤ (Cob3 k)))) (i : ℤ) :
    ∃ e : (((toKobDotl R k).obj K).obj.X i).ι ≃ (K.obj.X i).ι,
      ∀ a, (((toKobDotl R k).obj K).obj.X i).X a =
        (Cob3.toDotl R k).obj ((K.obj.X i).X (e a)) :=
  ⟨Equiv.refl _, fun _ => rfl⟩

/-- The two-term complex keeps one summand in the degrees `0` and `1`, and none in the degrees
`-1` and `2`. -/
theorem card_twoTerm {k : ℕ} (O : Smoothing k) (c : Cob3.freeOf O ⟶ Cob3.freeOf O) :
    Fintype.card (((toKobDotl R k).obj (twoTerm O c)).obj.X (-1)).ι = 0 ∧
      Fintype.card (((toKobDotl R k).obj (twoTerm O c)).obj.X 0).ι = 1 ∧
      Fintype.card (((toKobDotl R k).obj (twoTerm O c)).obj.X 1).ι = 1 ∧
      Fintype.card (((toKobDotl R k).obj (twoTerm O c)).obj.X 2).ι = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- On the Khovanov bracket it is the complex that the shifted complex over dotted cobordisms
has when the shifts are forgotten. -/
theorem nonempty_iso_forget_dottedKhovanovComplex {s : List Bool} (T : OrientedTangleDiagram s)
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    Nonempty ((komMapMat (ShiftedDotted.forget R s.length)).obj
        (dottedKhovanovComplex R T lo so) ≅
      (toKobDotl R s.length).obj (khovanovBracket T lo so)) :=
  ⟨forgetDottedKhovanovComplexIso R T lo so⟩

/-- It factors through Kob: entries of differentials and of chain maps may be taken modulo the
relations of `Cob³/l` first and then read over dotted cobordisms. -/
theorem factors_through_toKob {k : ℕ} {K L : Kom (Mat_ (Free ℤ (Cob3 k)))} (f : K ⟶ L) :
    (∀ i j a b, ((toKobDotl R k).obj K).obj.d i j a b =
        (Cob3l.toDotted R k).map (((toKob k).obj K).obj.d i j a b)) ∧
      ∀ i a b, ((toKobDotl R k).map f).hom.f i a b =
        (Cob3l.toDotted R k).map (((toKob k).map f).hom.f i a b) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- An entry that is one cobordism becomes the class of that cobordism without dots. -/
theorem twoTerm_d {k : ℕ} (O : Smoothing k) (C : Cobordism O O)
    (a : (((toKobDotl R k).obj (twoTerm O (Cob3.freeMk C))).obj.X 0).ι)
    (b : (((toKobDotl R k).obj (twoTerm O (Cob3.freeMk C))).obj.X 1).ι) :
    ((toKobDotl R k).obj (twoTerm O (Cob3.freeMk C))).obj.d 0 1 a b =
      Cob3Dotl.homMk R (DottedCobordism.ofCobordism C) := by
  have h : (twoTerm O (Cob3.freeMk C)).obj.d 0 1 a b = Cob3.freeMk C :=
    show (if (0 : ℤ) + 1 = 1 then Cob3.freeMk C else 0) = _ from if_pos rfl
  exact (congrArg (Free.lift ℤ (Cob3.toDotl R k)).map h).trans (Cob3.lift_toDotl_freeMk R C)

/-- A closed sphere as the differential of a two-term complex vanishes. -/
theorem twoTerm_sphere
    (a : (((toKobDotl R 0).obj (twoTerm (loops 0) (Cob3.freeMk (closedSurface 0)))).obj.X 0).ι)
    (b : (((toKobDotl R 0).obj (twoTerm (loops 0) (Cob3.freeMk (closedSurface 0)))).obj.X 1).ι) :
    ((toKobDotl R 0).obj (twoTerm (loops 0) (Cob3.freeMk (closedSurface 0)))).obj.d 0 1 a b = 0 :=
  (twoTerm_d R _ _ a b).trans
    (Cob3Dotl.homMk_ofCobordism_eq_zero_of_sphere R (closedSurface 0) (by decide))

/-- A closed torus as the differential becomes twice the identity of the empty smoothing, which
over the rational numbers is neither its negative nor zero. -/
theorem twoTerm_torus
    (a : (((toKobDotl ℚ 0).obj (twoTerm (loops 0) (Cob3.freeMk (closedSurface 1)))).obj.X 0).ι)
    (b : (((toKobDotl ℚ 0).obj (twoTerm (loops 0) (Cob3.freeMk (closedSurface 1)))).obj.X 1).ι) :
    let e : Cob3Dotl.of ℚ (loops 0) ⟶ Cob3Dotl.of ℚ (loops 0) :=
      ((toKobDotl ℚ 0).obj (twoTerm (loops 0) (Cob3.freeMk (closedSurface 1)))).obj.d 0 1 a b
    e = (2 : ℤ) • 𝟙 _ ∧ e ≠ -((2 : ℤ) • 𝟙 _) ∧ e ≠ 0 := by
  intro e
  have he : e = (2 : ℤ) • 𝟙 _ := by
    refine (twoTerm_d ℚ (loops 0) (closedSurface 1) a b).trans ?_
    rw [closedSurface, Cob3Dotl.homMk_ofCobordism_addClosed_one, two_zsmul]
    exact congrArg₂ (· + ·) (Cob3Dotl.homMk_id ℚ (loops 0)) (Cob3Dotl.homMk_id ℚ (loops 0))
  refine ⟨he, fun h => ?_, fun h => ?_⟩
  · have h2 : (4 : ℤ) • 𝟙 (Cob3Dotl.of ℚ (loops 0)) = 0 := by
      rw [show (4 : ℤ) = 2 + 2 from rfl, add_smul]
      exact (eq_neg_iff_add_eq_zero.1 (he.symm.trans h))
    have h3 := (Cob3Dotl.zsmul_id_eq_zero_iff ℚ (loops 0) 4).1 h2
    norm_num at h3
  · have h3 := (Cob3Dotl.zsmul_id_eq_zero_iff ℚ (loops 0) 2).1 (he.symm.trans h)
    norm_num at h3

/-- Over a ring of characteristic two the closed torus becomes zero: the coefficients are read
in the ring. -/
theorem twoTerm_torus_charTwo (h2 : (2 : R) = 0)
    (a : (((toKobDotl R 0).obj (twoTerm (loops 0) (Cob3.freeMk (closedSurface 1)))).obj.X 0).ι)
    (b : (((toKobDotl R 0).obj (twoTerm (loops 0) (Cob3.freeMk (closedSurface 1)))).obj.X 1).ι) :
    ((toKobDotl R 0).obj (twoTerm (loops 0) (Cob3.freeMk (closedSurface 1)))).obj.d 0 1 a b = 0 := by
  refine (twoTerm_d R (loops 0) (closedSurface 1) a b).trans ?_
  rw [closedSurface, Cob3Dotl.homMk_ofCobordism_addClosed_one]
  have h : (2 : ℤ) • 𝟙 (Cob3Dotl.of R (loops 0)) = 0 :=
    (Cob3Dotl.zsmul_id_eq_zero_iff R (loops 0) 2).2 (by exact_mod_cast h2)
  rw [two_zsmul] at h
  exact (congrArg₂ (· + ·) (Cob3Dotl.homMk_id R (loops 0)) (Cob3Dotl.homMk_id R (loops 0))).trans h

end DotlKobSanity

end BarNatan
