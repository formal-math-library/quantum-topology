import Canon.Lemmas.ComplementaryLemmas.MixedStratification.Orthogonal
import Canon.RepresentationTheory.Modular.Koszul.MixedDerived

/-!
# The strata of a mixed stratification

Every object of a stratum of a mixed stratification is a finite direct sum of shifts of twists of
the constant sheaf. So the t-structure of the stratum is the only one whose heart contains these
twists, and they are the objects of the heart with scalar endomorphisms.
-/

open CategoryTheory Limits Triangulated ComplementaryLemmas.OrthogonalGenerators

namespace ComplementaryLemmas.MixedStratification

variable {Λ : Type*} {k : Type*} [Field k] {D : Type*} [Category* D] [Preadditive D] [Linear k D]
  [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {S : Λ → Type*} [∀ w, Category* (S w)] [∀ w, Preadditive (S w)] [∀ w, Linear k (S w)]
  [∀ w, HasZeroObject (S w)] [∀ w, HasShift (S w) ℤ]
  [∀ w (n : ℤ), (shiftFunctor (S w) n).Additive] [∀ w, Pretriangulated (S w)]
  {le : Λ → Λ → Prop} (M : CategoryTheory.MixedStratification k D S le) (w : Λ)

/-- The twist of a stratum is that of the whole category, between extension and restriction. -/
noncomputable def tateStratumIso (n : ℤ) :
    M.jShriek w ⋙ M.tate n ⋙ M.iStar w ≅ M.tateStratum w n :=
  Functor.isoWhiskerLeft _ (M.iStarTateIso w n) ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (M.jShriekIStarIso w) _ ≪≫ Functor.leftUnitor _

/-- The twists of a stratum add up. -/
noncomputable def tateStratumAddIso (m n : ℤ) :
    M.tateStratum w (m + n) ≅ M.tateStratum w m ⋙ M.tateStratum w n :=
  (tateStratumIso M w (m + n)).symm ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (M.tateAddIso m n) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (M.iStarTateIso w n)) ≪≫
      (Functor.isoWhiskerLeft _ (Functor.associator _ _ _).symm ≪≫
        (Functor.associator _ _ _).symm) ≪≫ Functor.isoWhiskerRight (tateStratumIso M w m) _

/-- The zeroth twist of a stratum is the identity. -/
noncomputable def tateStratumZeroIso : M.tateStratum w 0 ≅ 𝟭 (S w) :=
  (tateStratumIso M w 0).symm ≪≫ Functor.isoWhiskerLeft _
    (Functor.isoWhiskerRight M.tateZeroIso _ ≪≫ Functor.leftUnitor _) ≪≫ M.jShriekIStarIso w

/-- The twists of a stratum are faithful. -/
theorem tateStratum_faithful (n : ℤ) : (M.jShriek w ⋙ M.tate n ⋙ M.iStar w).Faithful :=
  have : (M.tateStratum w n).Faithful := Functor.Faithful.of_comp_iso (H := 𝟭 (S w))
    ((tateStratumAddIso M w n (-n)).symm ≪≫
      eqToIso (congrArg (M.tateStratum w) (add_neg_cancel n)) ≪≫ tateStratumZeroIso M w)
  Functor.Faithful.of_iso (tateStratumIso M w n).symm

/-- Twisting forth and back. -/
noncomputable def tateStratumCancelIso (n : ℤ) (X : S w) :
    X ≅ (M.jShriek w ⋙ M.tate (-n) ⋙ M.iStar w).obj ((M.tateStratum w n).obj X) :=
  (tateStratumZeroIso M w).symm.app X ≪≫
    eqToIso (congrArg (fun n ↦ (M.tateStratum w n).obj X) (add_neg_cancel n).symm) ≪≫
    (tateStratumAddIso M w n (-n)).app X ≪≫ (tateStratumIso M w (-n)).symm.app _

/-- The twists of the constant sheaf have scalar endomorphisms. -/
theorem exists_eq_smul_id (n : ℤ)
    (f : (M.tateStratum w n).obj (M.E w) ⟶ (M.tateStratum w n).obj (M.E w)) :
    ∃ c : k, f = c • 𝟙 _ := by
  let e := tateStratumCancelIso M w n (M.E w)
  obtain ⟨c, hc⟩ := (M.bijective_smul_id w).2
    (e.hom ≫ (M.jShriek w ⋙ M.tate (-n) ⋙ M.iStar w).map f ≫ e.inv)
  have := tateStratum_faithful M w (-n)
  refine ⟨c, (M.jShriek w ⋙ M.tate (-n) ⋙ M.iStar w).map_injective ?_⟩
  rw [← cancel_epi e.hom, ← cancel_mono e.inv, Category.assoc, ← hc, Functor.map_smul]
  simp

/-- There are no maps between the twists of the constant sheaf but the endomorphisms. -/
theorem hom_tateStratum_eq_zero {i j n : ℤ} (h : i ≠ j ∨ n ≠ 0)
    (f : (M.tateStratum w i).obj (M.E w) ⟶ ((M.tateStratum w j).obj (M.E w))⟦n⟧) : f = 0 := by
  let G := M.jShriek w ⋙ M.tate (-i) ⋙ M.iStar w
  have := tateStratum_faithful M w (-i)
  let e := tateStratumCancelIso M w i (M.E w)
  let e' : G.obj (((M.tateStratum w j).obj (M.E w))⟦n⟧) ≅
      ((M.tateStratum w (j + -i)).obj (M.E w))⟦n⟧ :=
    (G.commShiftIso n).app _ ≪≫ (shiftFunctor (S w) n).mapIso
      ((tateStratumIso M w (-i)).app _ ≪≫ (tateStratumAddIso M w j (-i)).symm.app _)
  refine G.map_injective ?_
  rw [← cancel_epi e.hom, ← cancel_mono e'.hom, Functor.map_zero, comp_zero, zero_comp]
  exact M.E_hom_eq_zero w _ _ (h.imp_left fun h ↦ by omega) _

/-- Every object of a stratum is a finite direct sum of shifts of twists of the constant sheaf. -/
theorem exists_iso_biproduct_tateStratum (X : S w) : ∃ (N : ℕ) (i n : Fin N → ℤ),
    Nonempty (X ≅ ⨁ fun a ↦ ((M.tateStratum w (i a)).obj (M.E w))⟦n a⟧) :=
  exists_iso_biproduct (M.E_generates w) (exists_eq_smul_id M w)
    (fun _ _ _ h ↦ hom_tateStratum_eq_zero M w h) X

/-- The twists of the constant sheaf lie in the heart. -/
theorem heart_tateStratum (n : ℤ) : (M.tStratum w).heart ((M.tateStratum w n).obj (M.E w)) :=
  ⟨M.tateStratum_le w n _ (M.E_mem_heart w).1, M.tateStratum_ge w n _ (M.E_mem_heart w).2⟩

/-- The t-structure of a stratum is the only one whose heart contains the twists of the constant
sheaf. -/
theorem eq_tStratum {t : TStructure (S w)}
    (ht : ∀ n, t.heart ((M.tateStratum w n).obj (M.E w))) : t = M.tStratum w :=
  eq_of_heart (M.E_generates w) (exists_eq_smul_id M w)
    (fun _ _ _ h ↦ hom_tateStratum_eq_zero M w h) ht (heart_tateStratum M w)

/-- An object of the heart of a stratum with scalar endomorphisms is a twist of the constant
sheaf. -/
theorem exists_iso_tateStratum {X : S w} (hX : (M.tStratum w).heart X)
    (h : Function.Bijective fun c : k ↦ c • 𝟙 X) :
    ∃ n, Nonempty (X ≅ (M.tateStratum w n).obj (M.E w)) :=
  exists_iso_of_heart (M.E_generates w) (exists_eq_smul_id M w)
    (fun _ _ _ h ↦ hom_tateStratum_eq_zero M w h) (heart_tateStratum M w) hX h

end ComplementaryLemmas.MixedStratification
