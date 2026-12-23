/-
Splittings of convolutions with the morphisms that give counits and units.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Exactness
import Canon.Lemmas.CategoryTheory.Triangulated.SplitOfHomology
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Splittings of convolutions with counits and units of kernels

Let `G` on `X × Y` and `Q` on `Y × X` be kernels and `β` a morphism between `G * Q` and the
identity of `Y` with a cone `C`.  After composition with `G` it splits as soon as the degrees of
`C * G` and of `G` leave no room for anything else.  After composition with `Q` it splits as soon as
`Q` has no endomorphisms but invertible ones and zero and `Q * G` has cohomology in a degree in
which, after composition with `G`, neither the cone nor the complement of the identity in `Q * G`
has any.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.isSplitEpi_convolution_map_app`,
  `isSplitMono_convolution_map_app`
* `AlgebraicGeometry.GradedRingDiagram.isSplitEpi_convolution_obj_map`,
  `isSplitMono_convolution_obj_map`
-/

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

open DerivedCategory (homologyFunctor)

variable {ι κ : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] [LinearOrder κ] [Fintype κ]
  [Nonempty κ] {X : GradedRingDiagram {s : Finset ι // s.Nonempty}}
  {Y : GradedRingDiagram {s : Finset κ // s.Nonempty}}
  {G : DerivedCategory (X.prod Y).Modules} {Q : DerivedCategory (Y.prod X).Modules}
  {KX OX TX : DerivedCategory (X.prod X).Modules} {KY OY C : DerivedCategory (Y.prod Y).Modules}

omit [LinearOrder ι] [Fintype ι] [Nonempty ι] in
/-- A map onto the identity is split after composition with a kernel that lies in degrees below
those of the composite of the kernel with the cone. -/
theorem isSplitEpi_convolution_map_app {β : KY ⟶ OY} {γ : OY ⟶ C} {h : C ⟶ KY⟦(1 : ℤ)⟧}
    (hC : Triangle.mk β γ h ∈ distTriang _) (n : ℤ)
    (hG : (((convolution X Y Y).obj OY).obj G).IsLE n)
    (hCG : (((convolution X Y Y).obj C).obj G).IsGE (n + 1)) :
    IsSplitEpi (((convolution X Y Y).map β).app G) :=
  isSplitEpi_mor₁ (((convolution X Y Y).flip.obj G).map_distinguished _ hC)
    (DerivedCategory.TStructure.t.zero_of_isLE_of_isGE _ n (n + 1) (by omega) hG hCG)

omit [LinearOrder ι] [Fintype ι] [Nonempty ι] in
/-- A map from the identity is split after composition with a kernel that lies in degrees above
those of the composite of the kernel with the cone, moved by one. -/
theorem isSplitMono_convolution_map_app {β : OY ⟶ KY} {γ : KY ⟶ C} {h : C ⟶ OY⟦(1 : ℤ)⟧}
    (hC : Triangle.mk β γ h ∈ distTriang _) (n : ℤ)
    (hG : (((convolution X Y Y).obj OY).obj G).IsGE (n + 2))
    (hCG : (((convolution X Y Y).obj C).obj G).IsLE n) :
    IsSplitMono (((convolution X Y Y).map β).app G) :=
  isSplitMono_mor₁ (((convolution X Y Y).flip.obj G).map_distinguished _ hC)
    (DerivedCategory.TStructure.t.zero_of_isLE_of_isGE _ n (n + 1) (by omega) hCG
      (DerivedCategory.TStructure.t.isGE_shift (((convolution X Y Y).obj OY).obj G) (n + 2) 1
        (n + 1) (by omega)))

/-- A map onto the identity is split after composition with a kernel without endomorphisms but
invertible ones and zero, given a degree of cohomology seen by the identity alone. -/
theorem isSplitEpi_convolution_obj_map {η : OX ⟶ KX} {g : KX ⟶ TX} {δ : TX ⟶ OX⟦(1 : ℤ)⟧}
    (hT : Triangle.mk η g δ ∈ distTriang _) {β : KY ⟶ OY} {γ : OY ⟶ C} {h : C ⟶ KY⟦(1 : ℤ)⟧}
    (hC : Triangle.mk β γ h ∈ distTriang _)
    (a : ((convolution Y Y X).obj Q).obj KY ≅ ((convolution Y X X).obj KX).obj Q)
    (l : ((convolution Y X X).obj OX).obj Q ≅ Q) (r : ((convolution Y Y X).obj Q).obj OY ≅ Q)
    (hQ : ∀ e : Q ⟶ Q, e ≠ 0 → IsIso e) (j : ℤ)
    (hC₀ : IsZero ((homologyFunctor (X.prod X).Modules j).obj
      (((convolution X Y X).obj (((convolution Y Y X).obj Q).obj C)).obj G)))
    (hT₀ : IsZero ((homologyFunctor (X.prod X).Modules j).obj
      (((convolution X Y X).obj (((convolution Y X X).obj TX).obj Q)).obj G)))
    (hQG : ¬IsZero ((homologyFunctor (X.prod X).Modules j).obj
      (((convolution X Y X).obj Q).obj G))) :
    IsSplitEpi (((convolution Y Y X).obj Q).map β) := by
  let W := (convolution X Y X).flip.obj G
  let H := W ⋙ homologyFunctor (X.prod X).Modules j
  have hβ : Epi (H.map (((convolution Y Y X).obj Q).map β)) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff _
      (W.map_distinguished _ (((convolution Y Y X).obj Q).map_distinguished _ hC)) j).2
      (hC₀.eq_of_tgt _ _)
  have hf : Epi (H.map (a.inv ≫ ((convolution Y Y X).obj Q).map β ≫ r.hom)) := by
    rw [H.map_comp, H.map_comp]
    exact epi_comp' inferInstance (epi_comp' hβ inferInstance)
  obtain ⟨⟨(s : Q ⟶ ((convolution Y X X).obj KX).obj Q),
    (hs : s ≫ a.inv ≫ ((convolution Y Y X).obj Q).map β ≫ r.hom = 𝟙 Q)⟩⟩ :=
    (isSplitEpi_of_epi_map H
    (((convolution Y X X).flip.obj Q).map_distinguished _ hT)
    (a.inv ≫ ((convolution Y Y X).obj Q).map β ≫ r.hom)
    (fun (e : ((convolution Y X X).obj OX).obj Q ⟶ Q) he => by
      have := hQ (l.inv ≫ e) fun h0 => he ((cancel_epi l.inv).1 (h0.trans comp_zero.symm))
      exact IsIso.of_isIso_comp_left l.inv e)
    hf hT₀ hQG).exists_splitEpi
  exact IsSplitEpi.mk' ⟨r.hom ≫ s ≫ a.inv, (cancel_mono r.hom).1 (by
    simp only [Category.assoc]
    rw [hs]
    simp)⟩

/-- A map from the identity is split after composition with a kernel without endomorphisms but
invertible ones and zero, given a degree of cohomology seen by the identity alone. -/
theorem isSplitMono_convolution_obj_map {k : TX ⟶ KX} {ε : KX ⟶ OX} {δ : OX ⟶ TX⟦(1 : ℤ)⟧}
    (hT : Triangle.mk k ε δ ∈ distTriang _) {β : OY ⟶ KY} {γ : KY ⟶ C} {h : C ⟶ OY⟦(1 : ℤ)⟧}
    (hC : Triangle.mk β γ h ∈ distTriang _)
    (a : ((convolution Y Y X).obj Q).obj KY ≅ ((convolution Y X X).obj KX).obj Q)
    (l : ((convolution Y X X).obj OX).obj Q ≅ Q) (r : ((convolution Y Y X).obj Q).obj OY ≅ Q)
    (hQ : ∀ e : Q ⟶ Q, e ≠ 0 → IsIso e) (i j : ℤ) (hij : i + 1 = j)
    (hC₀ : IsZero ((homologyFunctor (X.prod X).Modules i).obj
      (((convolution X Y X).obj (((convolution Y Y X).obj Q).obj C)).obj G)))
    (hT₀ : IsZero ((homologyFunctor (X.prod X).Modules j).obj
      (((convolution X Y X).obj (((convolution Y X X).obj TX).obj Q)).obj G)))
    (hQG : ¬IsZero ((homologyFunctor (X.prod X).Modules j).obj
      (((convolution X Y X).obj Q).obj G))) :
    IsSplitMono (((convolution Y Y X).obj Q).map β) := by
  let W := (convolution X Y X).flip.obj G
  let H := W ⋙ homologyFunctor (X.prod X).Modules j
  have hβ : Mono (H.map (((convolution Y Y X).obj Q).map β)) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff _
      (W.map_distinguished _ (((convolution Y Y X).obj Q).map_distinguished _ hC)) i j hij).2
      (hC₀.eq_of_src _ _)
  have hf : Mono (H.map (r.inv ≫ ((convolution Y Y X).obj Q).map β ≫ a.hom)) := by
    rw [H.map_comp, H.map_comp]
    exact mono_comp' inferInstance (mono_comp' hβ inferInstance)
  obtain ⟨⟨(s : ((convolution Y X X).obj KX).obj Q ⟶ Q),
    (hs : (r.inv ≫ ((convolution Y Y X).obj Q).map β ≫ a.hom) ≫ s = 𝟙 Q)⟩⟩ :=
    (isSplitMono_of_mono_map H
    (((convolution Y X X).flip.obj Q).map_distinguished _ hT)
    (r.inv ≫ ((convolution Y Y X).obj Q).map β ≫ a.hom)
    (fun (e : Q ⟶ ((convolution Y X X).obj OX).obj Q) he => by
      have := hQ (e ≫ l.hom) fun h0 => he ((cancel_mono l.hom).1 (h0.trans zero_comp.symm))
      exact IsIso.of_isIso_comp_right e l.hom)
    hf hT₀ hQG).exists_splitMono
  exact IsSplitMono.mk' ⟨a.hom ≫ s ≫ r.inv, (cancel_epi r.inv).1 (by
    have := congrArg (· ≫ r.inv) hs
    simpa using this)⟩

end AlgebraicGeometry.GradedRingDiagram

end
