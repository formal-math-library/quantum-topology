import Canon.Lemmas.Checks.Soergel.CrossingMaps
import Canon.Soergel.CartanRouquier

/-!
# Bott–Samelson bimodules and Rouquier complexes of words

For simple reflections of a realization the Bott–Samelson bimodule of a word is the tensor product
of the bimodules `B_s` of its letters, in every bracketing.  Jensen's complexes `F_s` and `E_s`, the
second one with the map `1 ↦ ½ (α_s ⊗ 1 + 1 ⊗ α_s)`, give the Rouquier complex of every word.

## Main results

* `Checks.SoergelComplexes.nonempty_bottSamelson_singleton_iso`,
  `Checks.SoergelComplexes.nonempty_bottSamelson_append_iso`: the Bott–Samelson bimodules.
* `Checks.SoergelComplexes.nonempty_iso_bottSamelson`: they are determined by these two rules.
* `Checks.SoergelComplexes.nonempty_halfRouquier_iso`: the complexes with the factor one half.
-/

open CategoryTheory Soergel BimoduleComplex

noncomputable section

namespace Checks.SoergelComplexes

section Tensor

variable {k : Type} [CommRing k] {n : ℕ} {M M' N N' : BimoduleComplex k n}

/-- A morphism of complexes of graded bimodules is a bimodule map of bidegree zero. -/
theorem isBimodHom_hom (f : (⟨M⟩ : BigradedComplex k n) ⟶ ⟨M'⟩) : IsBimodHom M M' 0 0 f.1 :=
  (isBimodHom_zero_iff_isHom 0 f.1).2 f.2.1

/-- The tensor product of two morphisms of complexes of graded bimodules. -/
def tensorHom (f : (⟨M⟩ : BigradedComplex k n) ⟶ ⟨M'⟩) (g : (⟨N⟩ : BigradedComplex k n) ⟶ ⟨N'⟩) :
    (⟨M.tensor N⟩ : BigradedComplex k n) ⟶ ⟨M'.tensor N'⟩ :=
  ⟨tensorMap f.1 g.1 (isBimodHom_hom f).xr (isBimodHom_hom g).xl,
    (isBimodHom_zero_iff_isHom 0 _).1
      (((isBimodHom_hom f).tensorMap (isBimodHom_hom g)).congr_deg (add_zero 0) (add_zero 0)),
    tensor_ext M N fun m m' => by
      have hf : f.1 (M.d m) = M'.d (f.1 m) := LinearMap.congr_fun f.2.2 m
      have hg : g.1 (N.d m') = N'.d (g.1 m') := LinearMap.congr_fun g.2.2 m'
      simp only [LinearMap.comp_apply, tensor_d_tmul, map_add, tensorMap_tmul, hf, hg,
        (isBimodHom_hom f).sign_apply_zero]⟩

/-- The tensor product of two isomorphisms of complexes of graded bimodules. -/
def tensorIso (e : (⟨M⟩ : BigradedComplex k n) ≅ ⟨M'⟩) (e' : (⟨N⟩ : BigradedComplex k n) ≅ ⟨N'⟩) :
    (⟨M.tensor N⟩ : BigradedComplex k n) ≅ ⟨M'.tensor N'⟩ where
  hom := tensorHom e.hom e'.hom
  inv := tensorHom e.inv e'.inv
  hom_inv_id := Subtype.ext <| tensor_ext M N fun m m' => by
    have h (x : M.carrier) : e.inv.1 (e.hom.1 x) = x :=
      LinearMap.congr_fun (congrArg Subtype.val e.hom_inv_id) x
    have h' (x : N.carrier) : e'.inv.1 (e'.hom.1 x) = x :=
      LinearMap.congr_fun (congrArg Subtype.val e'.hom_inv_id) x
    change tmul M N (e.inv.1 (e.hom.1 m)) (e'.inv.1 (e'.hom.1 m')) = tmul M N m m'
    rw [h, h']
  inv_hom_id := Subtype.ext <| tensor_ext M' N' fun m m' => by
    have h (x : M'.carrier) : e.hom.1 (e.inv.1 x) = x :=
      LinearMap.congr_fun (congrArg Subtype.val e.inv_hom_id) x
    have h' (x : N'.carrier) : e'.hom.1 (e'.inv.1 x) = x :=
      LinearMap.congr_fun (congrArg Subtype.val e'.inv_hom_id) x
    change tmul M' N' (e.hom.1 (e.inv.1 m)) (e'.hom.1 (e'.inv.1 m')) = tmul M' N' m m'
    rw [h, h']

/-- The tensor product of complexes of graded bimodules is associative. -/
def assocIso (M N P : BimoduleComplex k n) :
    (⟨(M.tensor N).tensor P⟩ : BigradedComplex k n) ≅ ⟨M.tensor (N.tensor P)⟩ :=
  isoOfEquiv (assocEquiv M N P) (assocEquiv_isBimodHom M N P) (assocEquiv_d M N P)

end Tensor

variable {k : Type} [Field k] {n : ℕ} {B : Type*} {W : CoxeterMatrix B}
  (P : W.Realization k (Fin n → k))

/-- The Bott–Samelson bimodule of one letter is `B_s`. -/
theorem nonempty_bottSamelson_singleton_iso (s : B) :
    Nonempty ((⟨cartanBottSamelson k P [s]⟩ : BigradedComplex k n) ≅ ⟨reflectionBimodule k P s⟩) :=
  ⟨(rightUnitIso _).symm⟩

/-- **The Bott–Samelson bimodule of a product of words** is the tensor product. -/
theorem nonempty_bottSamelson_append_iso (w w' : List B) :
    Nonempty ((⟨cartanBottSamelson k P (w ++ w')⟩ : BigradedComplex k n) ≅
      ⟨(cartanBottSamelson k P w).tensor (cartanBottSamelson k P w')⟩) := by
  induction w with
  | nil => exact ⟨leftUnitIso _⟩
  | cons s w ih => exact ih.map fun e => tensorIso (Iso.refl _) e ≪≫ (assocIso _ _ _).symm

/-- **The Bott–Samelson bimodules are the tensor products of the `B_s`**: a family of bimodules for
the words that are not empty, which is `B_s` for one letter and a tensor product for a product of
words, consists of them. -/
theorem nonempty_iso_bottSamelson (F : List B → BimoduleComplex k n)
    (h1 : ∀ s, Nonempty ((⟨F [s]⟩ : BigradedComplex k n) ≅ ⟨reflectionBimodule k P s⟩))
    (h2 : ∀ w w', w ≠ [] → w' ≠ [] →
      Nonempty ((⟨F (w ++ w')⟩ : BigradedComplex k n) ≅ ⟨(F w).tensor (F w')⟩))
    {w : List B} (hw : w ≠ []) :
    Nonempty ((⟨F w⟩ : BigradedComplex k n) ≅ ⟨cartanBottSamelson k P w⟩) := by
  induction w with
  | nil => exact absurd rfl hw
  | cons s w ih =>
    rcases eq_or_ne w [] with rfl | h
    · exact (h1 s).map fun e => e ≪≫ (nonempty_bottSamelson_singleton_iso P s).some.symm
    · exact ⟨(h2 [s] w (by simp) h).some ≪≫ tensorIso (h1 s).some (ih h).some⟩

variable [CharZero k]

/-- The map `R(-1) → B_s` with `1 ↦ α_s ⊗ 1 + 1 ⊗ α_s`. -/
def unitHom (s : B) :
    ((regular k n).shift 1 (-1)).carrier →ₗ[k] (reflectionBimodule k P s).carrier :=
  reflectionUnit k P s

/-- The complex `E_s = (R(-1) → B_s)` of Jensen, with the map `1 ↦ ½ (α_s ⊗ 1 + 1 ⊗ α_s)`. -/
def halfNegative (s : B) : BimoduleComplex k n :=
  cone ((regular k n).shift 1 (-1)) (reflectionBimodule k P s) ((2⁻¹ : k) • unitHom P s)
    ((isBimodHom_zero_iff_isHom 1 _).1
      (((isBimodHom_zero_iff_isHom 1 _).2 (reflectionUnit_isHom k P s)).smul _))
    (comp_add_comp_eq_zero _ _ _ (shift_d_eq_zero _ _ _ rfl) rfl)

/-- The tensor product of Jensen's complexes `F_s` and `E_s` over the letters of a word. -/
def halfRouquier (w : List (B × Bool)) : BimoduleComplex k n :=
  w.foldr (fun x M => tensor (if x.2 then cartanPositive k P x.1 else halfNegative P x.1) M)
    (regular k n)

/-- Jensen's complex of a letter is the one without the factor one half. -/
theorem nonempty_letter_iso (x : B × Bool) :
    Nonempty
      ((⟨if x.2 then cartanPositive k P x.1 else halfNegative P x.1⟩ : BigradedComplex k n) ≅
        ⟨if x.2 then cartanPositive k P x.1 else cartanNegative k P x.1⟩) := by
  split_ifs
  · exact ⟨Iso.refl _⟩
  · exact ⟨coneIsoOfUnit (Units.mk0 (2⁻¹ : k) (inv_ne_zero two_ne_zero)) rfl⟩

/-- **The Rouquier complex of a word** is the tensor product of Jensen's complexes. -/
theorem nonempty_halfRouquier_iso (w : List (B × Bool)) :
    Nonempty ((⟨halfRouquier P w⟩ : BigradedComplex k n) ≅ ⟨rouquierCartan k P w⟩) := by
  unfold halfRouquier rouquierCartan
  induction w with
  | nil =>
    rw [List.foldr_nil, List.foldr_nil]
    exact ⟨Iso.refl _⟩
  | cons x w ih =>
    rw [List.foldr_cons, List.foldr_cons]
    exact ⟨tensorIso (nonempty_letter_iso P x).some ih.some⟩

end Checks.SoergelComplexes

end
