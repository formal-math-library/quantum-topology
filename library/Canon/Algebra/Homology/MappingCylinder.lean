/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Algebra/Homology/HomotopyCofiber.lean
  Copyright (c) 2023 Joël Riou. Authors: Joël Riou
-/
import Canon.Algebra.Homology.TensorProduct
import Canon.Algebra.Homology.HModelStructure
import Mathlib.Algebra.Homology.HomotopyCofiber
import Mathlib.CategoryTheory.MorphismProperty.Factorization

universe v u

open CategoryTheory Limits Category Preadditive Opposite

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {α : Type*} {c : ComplexShape α} [DecidableRel c.Rel] {X Y : HomologicalComplex C c}
  (f : X ⟶ Y)

/-- The mapping cylinder `Mf = Y ∪_f (X ⊗ I)` of a chain map `f : X ⟶ Y`: the homotopy cofiber of
`(f, -𝟙) : X ⟶ Y ⊞ X`, degree `n` being `X_{n-1} ⊕ Y_n ⊕ X_n`.
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Barthel–May–Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159,
Definition 3.12; (3.14) and proof of Lemma 3.13; Lück, A Basic Introduction to Surgery Theory,
Definition 2.6; Weibel, The K-book, Chapter IV.
Catalogue: ht-con-mapping-cylinder-factorization. -/
noncomputable abbrev mappingCylinder : HomologicalComplex C c :=
  homotopyCofiber (biprod.lift f (-𝟙 X))

namespace mappingCylinder

/-- The inclusion `j : X ⟶ Mf`, `j(x) = x ⊗ [1]`, at the free end of the cylinder.
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Barthel–May–Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159,
Definition 3.12; (3.14) and proof of Lemma 3.13; Lück, A Basic Introduction to Surgery Theory,
Definition 2.6; Weibel, The K-book, Chapter IV.
Catalogue: ht-con-mapping-cylinder-factorization. -/
noncomputable def ι : X ⟶ mappingCylinder f := biprod.inr ≫ homotopyCofiber.inr _

/-- The inclusion `i : Y ⟶ Mf`, `i(y) = y`, of the target (glued to `X ⊗ [0]` along `f`).
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Barthel–May–Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159,
Definition 3.12; (3.14) and proof of Lemma 3.13; Lück, A Basic Introduction to Surgery Theory,
Definition 2.6; Weibel, The K-book, Chapter IV.
Catalogue: ht-con-mapping-cylinder-factorization. -/
noncomputable def ιTarget : Y ⟶ mappingCylinder f := biprod.inl ≫ homotopyCofiber.inr _

/-- The retraction `r : Mf ⟶ Y`, `r(y) = y`, `r(x ⊗ [1]) = f x`, `r(x ⊗ [I]) = 0`.
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Barthel–May–Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159,
Definition 3.12; (3.14) and proof of Lemma 3.13; Lück, A Basic Introduction to Surgery Theory,
Definition 2.6; Weibel, The K-book, Chapter IV.
Catalogue: ht-con-mapping-cylinder-factorization. -/
noncomputable def π : mappingCylinder f ⟶ Y :=
  homotopyCofiber.desc _ (biprod.desc (𝟙 Y) f) (Homotopy.ofEq (by simp))

set_option backward.isDefEq.respectTransparency false in
/-- The homotopy `r ≫ i ≃ 𝟙`, `h(x ⊗ [1]) = x ⊗ [I]`, zero on `Y` and `X ⊗ [I]` (every degree
receiving a differential, as for `ℤ`-graded chain complexes).
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Barthel–May–Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159,
Definition 3.12; (3.14) and proof of Lemma 3.13; Lück, A Basic Introduction to Surgery Theory,
Definition 2.6; Weibel, The K-book, Chapter IV.
Catalogue: ht-con-mapping-cylinder-factorization. -/
noncomputable def πCompιTargetHomotopy (hc : ∀ j, ∃ i, c.Rel i j) :
    Homotopy (π f ≫ ιTarget f) (𝟙 (mappingCylinder f)) :=
  let h : ∀ i j, c.Rel j i → ((mappingCylinder f).X i ⟶ (mappingCylinder f).X j) :=
    fun i j hij => homotopyCofiber.sndX (biprod.lift f (-𝟙 X)) i ≫ (biprod.snd : Y ⊞ X ⟶ X).f i ≫
      homotopyCofiber.inlX (biprod.lift f (-𝟙 X)) i j hij
  have hπ (i j : α) (hij : c.Rel j i) {Z : C} (g : Y.X j ⟶ Z) :
      homotopyCofiber.inlX (biprod.lift f (-𝟙 X)) i j hij ≫ (π f).f j ≫ g = 0 := by simp [π]
  have hl (i j : α) (hij : c.Rel j i) : homotopyCofiber.inlX (biprod.lift f (-𝟙 X)) i j hij ≫
      (Homotopy.nullHomotopicMap' h).f j =
        homotopyCofiber.inlX (biprod.lift f (-𝟙 X)) i j hij ≫ (π f ≫ ιTarget f - 𝟙 _).f j := by
    rw [sub_f_apply, comp_f, id_f]
    by_cases! hj : ∃ k, c.Rel k j
    · obtain ⟨k, hjk⟩ := hj
      simp only [h, assoc, Homotopy.nullHomotopicMap'_f hjk hij, homotopyCofiber_d,
        homotopyCofiber.d_sndX_assoc _ _ _ hij, add_comp, comp_add,
        homotopyCofiber.inlX_fstX_assoc, homotopyCofiber.inlX_sndX_assoc, zero_comp, add_zero,
        comp_sub, hπ, zero_sub, ← comp_f_assoc, biprod.lift_snd, neg_f_apply, id_f, neg_comp,
        id_comp]
      exact congrArg Neg.neg (comp_id _).symm
    · simp only [h, Homotopy.nullHomotopicMap'_f_of_not_rel_right hij hj, homotopyCofiber_d,
        assoc, comp_sub, homotopyCofiber.d_sndX_assoc _ _ _ hij, add_comp, comp_add,
        zero_comp, add_zero, homotopyCofiber.inlX_fstX_assoc, homotopyCofiber.inlX_sndX_assoc,
        ← comp_f_assoc, biprod.lift_snd, neg_f_apply, id_f, neg_comp, id_comp, hπ, zero_sub]
      exact congrArg Neg.neg (comp_id _).symm
  have hr (j : α) : homotopyCofiber.inrX (biprod.lift f (-𝟙 X)) j ≫
      (Homotopy.nullHomotopicMap' h).f j =
        homotopyCofiber.inrX (biprod.lift f (-𝟙 X)) j ≫ (π f ≫ ιTarget f - 𝟙 _).f j := by
    have hφ : biprod.lift f (-𝟙 X) = f ≫ biprod.inl - biprod.inr :=
      biprod.hom_ext _ _ (by simp) (by simp)
    obtain ⟨i, hij⟩ := hc j
    rw [sub_f_apply, comp_f, id_f]
    by_cases hj : ∃ k, c.Rel j k
    · obtain ⟨k, hjk⟩ := hj
      simp only [h, Homotopy.nullHomotopicMap'_f hij hjk, homotopyCofiber_d, assoc, comp_add,
        homotopyCofiber.inrX_d_assoc, homotopyCofiber.inrX_sndX_assoc, comp_sub, π,
        homotopyCofiber.inrX_desc_f_assoc, ← Hom.comm_assoc,
        homotopyCofiber.inlX_d _ _ _ _ _ hjk, comp_neg, add_neg_cancel_left]
      rw [← cancel_epi (biprodXIso Y X j).inv]
      ext
      · simp [ιTarget]
      · simp [ιTarget, hφ]
    · simp only [not_exists] at hj
      simp only [h, assoc, Homotopy.nullHomotopicMap'_f_of_not_rel_left hij hj,
        homotopyCofiber_d, homotopyCofiber.inlX_d' _ _ _ _ (hj _),
        homotopyCofiber.inrX_sndX_assoc, comp_sub, π, homotopyCofiber.inrX_desc_f_assoc]
      rw [← cancel_epi (biprodXIso Y X j).inv]
      ext
      · simp [ιTarget]
      · simp [ιTarget, hφ]
  have heq : Homotopy.nullHomotopicMap' h = π f ≫ ιTarget f - 𝟙 _ := by
    ext i
    by_cases hi : c.Rel i (c.next i)
    · exact homotopyCofiber.ext_from_X (biprod.lift f (-𝟙 X)) (c.next i) i hi (hl _ _ hi) (hr i)
    · exact homotopyCofiber.ext_from_X' (biprod.lift f (-𝟙 X)) i hi (hr i)
  Homotopy.equivSubZero.symm ((Homotopy.ofEq heq.symm).trans (Homotopy.nullHomotopy' h))

/-- The homotopy equivalence `r : Mf ⟶ Y` with homotopy inverse `i` (`i ≫ r = 𝟙`).
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Barthel–May–Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159,
Definition 3.12; (3.14) and proof of Lemma 3.13; Lück, A Basic Introduction to Surgery Theory,
Definition 2.6; Weibel, The K-book, Chapter IV.
Catalogue: ht-con-mapping-cylinder-factorization. -/
noncomputable def homotopyEquiv (hc : ∀ j, ∃ i, c.Rel i j) :
    HomotopyEquiv (mappingCylinder f) Y where
  hom := π f
  inv := ιTarget f
  homotopyHomInvId := πCompιTargetHomotopy f hc
  homotopyInvHomId := Homotopy.ofEq (by simp [ιTarget, π])

end mappingCylinder

/-- The mapping-cylinder factorization `f = j ≫ r`, `X ⟶ Mf ⟶ Y`, with `r` a homotopy equivalence
(by May–Ponto Proposition 18.3.6, `j` is then an h-cofibration).
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Barthel–May–Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159,
Definition 3.12.
Catalogue: ht-con-mapping-cylinder-factorization. -/
noncomputable def mappingCylinderFactorization (hc : ∀ j, ∃ i, c.Rel i j) :
    MorphismProperty.MapFactorizationData ⊤ (homotopyEquivalences C c) f where
  Z := mappingCylinder f
  i := mappingCylinder.ι f
  p := mappingCylinder.π f
  fac := by simp [mappingCylinder.ι, mappingCylinder.π]
  hi := trivial
  hp := ⟨mappingCylinder.homotopyEquiv f hc, rfl⟩

section Cocylinder

attribute [local instance] ComplexShape.decidableRelSymm

/-- The mapping cocylinder `Nf = X ×_Y Y^I` of a chain map `f : X ⟶ Y` (paths starting at `f x`):
the dual of the mapping cylinder, `(M (f.op)).unop`, degree `n` being `X_n ⊕ Y_n ⊕ Y_{n+1}`.
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Barthel–May–Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159,
Definition 3.12; (3.14) and proof of Lemma 3.13; Lück, A Basic Introduction to Surgery Theory,
Definition 2.6; Weibel, The K-book, Chapter IV.
Catalogue: ht-con-mapping-cylinder-factorization. -/
noncomputable def mappingCocylinder : HomologicalComplex C c :=
  (unopFunctor C c.symm).obj (op (mappingCylinder ((opFunctor C c).map f.op)))

namespace mappingCocylinder

/-- The inclusion `ν : X ⟶ Nf`, `ν(x) = (x, constant path at f x)`.
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Barthel–May–Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159,
Definition 3.12; (3.14) and proof of Lemma 3.13; Lück, A Basic Introduction to Surgery Theory,
Definition 2.6; Weibel, The K-book, Chapter IV.
Catalogue: ht-con-mapping-cylinder-factorization. -/
noncomputable def ι : X ⟶ mappingCocylinder f :=
  (unopFunctor C c.symm).map (mappingCylinder.π ((opFunctor C c).map f.op)).op

/-- The end-point projection `ρ : Nf ⟶ Y`, `ρ(x, ω) = ω(1)`.
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Barthel–May–Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159,
Definition 3.12; (3.14) and proof of Lemma 3.13; Lück, A Basic Introduction to Surgery Theory,
Definition 2.6; Weibel, The K-book, Chapter IV.
Catalogue: ht-con-mapping-cylinder-factorization. -/
noncomputable def π : mappingCocylinder f ⟶ Y :=
  (unopFunctor C c.symm).map (mappingCylinder.ι ((opFunctor C c).map f.op)).op

/-- The projection `Nf ⟶ X`, `(x, ω) ↦ x`, homotopy inverse to `ν`.
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Barthel–May–Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159,
Definition 3.12; (3.14) and proof of Lemma 3.13; Lück, A Basic Introduction to Surgery Theory,
Definition 2.6; Weibel, The K-book, Chapter IV.
Catalogue: ht-con-mapping-cylinder-factorization. -/
noncomputable def πSource : mappingCocylinder f ⟶ X :=
  (unopFunctor C c.symm).map (mappingCylinder.ιTarget ((opFunctor C c).map f.op)).op

/-- The homotopy equivalence `ν : X ⟶ Nf` with homotopy inverse `Nf ⟶ X` (`ν ≫ (Nf ⟶ X) = 𝟙`).
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Barthel–May–Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159,
Definition 3.12; (3.14) and proof of Lemma 3.13; Lück, A Basic Introduction to Surgery Theory,
Definition 2.6; Weibel, The K-book, Chapter IV.
Catalogue: ht-con-mapping-cylinder-factorization. -/
noncomputable def homotopyEquiv (hc : ∀ i, ∃ j, c.Rel i j) :
    HomotopyEquiv X (mappingCocylinder f) where
  hom := ι f
  inv := πSource f
  homotopyHomInvId := Homotopy.ofEq (Quiver.Hom.op_inj ((opFunctor C c).map_injective
    (show mappingCylinder.ιTarget _ ≫ mappingCylinder.π _ = 𝟙 _ by
      simp only [mappingCylinder.ιTarget, mappingCylinder.π, assoc, homotopyCofiber.inr_desc]
      exact biprod.inl_desc _ _)))
  homotopyInvHomId := (mappingCylinder.πCompιTargetHomotopy _ hc).unop

end mappingCocylinder

/-- The mapping-cocylinder factorization `f = ν ≫ ρ`, `X ⟶ Nf ⟶ Y`, with `ν` a homotopy
equivalence (by May–Ponto Proposition 18.3.6, `ρ` is then an h-fibration).
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Barthel–May–Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159,
Definition 3.12.
Catalogue: ht-con-mapping-cylinder-factorization. -/
noncomputable def mappingCocylinderFactorization (hc : ∀ i, ∃ j, c.Rel i j) :
    MorphismProperty.MapFactorizationData (homotopyEquivalences C c) ⊤ f where
  Z := mappingCocylinder f
  i := mappingCocylinder.ι f
  p := mappingCocylinder.π f
  fac := Quiver.Hom.op_inj ((opFunctor C c).map_injective
    (mappingCylinderFactorization ((opFunctor C c).map f.op) hc).fac)
  hi := ⟨mappingCocylinder.homotopyEquiv f hc, rfl⟩
  hp := trivial

end Cocylinder

end HomologicalComplex
