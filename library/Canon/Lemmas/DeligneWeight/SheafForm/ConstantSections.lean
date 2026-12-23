/-
The derived direct image of the constants and the singular cochains.
-/
import Canon.Lemmas.DeligneWeight.SheafForm.CochainFunctor
import Canon.Lemmas.DeligneWeight.SheafForm.Restriction
import Canon.Lemmas.DeligneWeight.SheafForm.SectionsFunctor

/-!
# The constants as singular cochains

The constants on a space `U` are singular cochains of degree `0`.  So for a continuous map
`j : U → X` the global sections of `R j_* ℚ` map to the derived sections of the singular cochains of
`U`.  If `U` is locally contractible, the cochains resolve the constants, and over each open subset
of `X` the map is bijective on cohomology.

## Main definitions

* `FurtherNotions.DeligneWeight.constantsToCochains`: the map, natural in `j`.

## Main results

* `FurtherNotions.DeligneWeight.isLocalQuasiIso_constantsToCochains`
-/

open AlgebraicTopology ComparisonTheorems.DeligneWeight CategoryTheory FarTopology.CochainSheaf Opposite
  TopCat.Presheaf TopologicalSpace

noncomputable section

namespace FurtherNotions.DeligneWeight

variable (j : Arrow TopCat.{0})

/-- The constants as cochains, from the global sections of `R j_* ℚ` to the derived sections of the
singular cochains. -/
def constantsHom :
    (globalSections (derivedImageCoboundary j) (derivedImageCoboundary_comp j) coarseSteps).Hom
      ((derivedSections (cochainPresheafD ℚ j.left) (cochainPresheafD_comp j.left)
        coarseSteps).pushforward j.hom) where
  f := (LinearMap.pi fun b => LinearMap.single ℚ
    (fun q => (godement (cochainPresheaf ℚ j.left q) (b + 1)).obj (op ⊤)) 0 ∘ₗ
      constantGerms (X := j.left) ⊤ ∘ₗ LinearMap.proj b).toAddMonoidHom
  f_d a := by
    let v : DerivedSections (cochainPresheaf ℚ j.left) := fun b =>
      Pi.single 0 (constantGerms (X := j.left) ⊤ (a b))
    change (fun b => Pi.single 0 (constantGerms (X := j.left) ⊤
      (sectionsCoboundary (derivedImageCoboundary j) a b))) =
        DerivedSections.coboundary (cochainPresheafD ℚ j.left) v
    have h (b q : ℕ) : innerSum (cochainPresheafD ℚ j.left) v b q = 0 := by
      rcases q with _ | _ | q
      · rfl
      · have h := godementMap_comp (constantPresheafHom ℚ j.left) (cochainPresheafD ℚ j.left 0)
          (b + 1)
        rw [constantPresheafHom_comp, godementMap_zero] at h
        exact (congrArg (fun φ => φ.app (op ⊤) (a b)) h).symm
      · exact map_zero _
    funext b q
    rw [coboundary_apply, h, zero_add]
    rcases q with _ | q
    · rw [pow_zero, one_smul]
      rcases b with _ | b
      · exact map_zero _
      · exact (godementCoboundary_constantGerms (a b)).symm
    · rcases b with _ | b
      · exact (smul_zero _).symm
      · exact ((congrArg _ (map_zero _)).trans (smul_zero _)).symm
  f_mem {V n m a} ha b q := by
    rcases q with _ | q
    · refine ⟨fun h => (congrArg (constantGerms (X := j.left) ⊤)
        ((ha b).1 (by simpa using h))).trans (map_zero _), fun y hy => ?_⟩
      rcases le_or_gt 0 m with hm | hm
      · rw [stalkTruncation_coarseSteps_of_nonneg hm]
        trivial
      · have h := (ha b).2 (j.hom y) hy
        rw [stalkTruncation_coarseSteps_of_neg hm] at h ⊢
        exact (germAt_app (godementMap (constantPresheafHom ℚ j.left) (b + 1)) (a b)).trans
          ((congrArg _ (germAt_eq_zero_of_pushforward h)).trans (map_zero _))
    · exact ⟨fun _ => rfl, fun y _ => (map_zero (germAt _ y)).symm ▸ zero_mem _⟩

/-- The **constants as singular cochains**, with the canonical truncations of `R j_* ℚ`. -/
def constantsToCochains : sectionsFunctor.Hom cochainFunctor where
  app j := (constantsHom j).truncate
  app_map {j' j} f a := by
    funext b q
    rcases q with _ | q
    · have h := congrArg (fun φ => φ.app (op ⊤) (a b))
        (godementMap_comp_godementPullback f.left (constantPresheafHom ℚ j'.left) (b + 1))
      have h' := congrArg (fun φ => φ.app (op ⊤) (a b))
        (godementMap_comp (constantPresheafHom ℚ j.left) (cochainPullback f.left 0) (b + 1))
      exact h.symm.trans (congrArg
        ((godementPullback f.left (cochainPresheaf ℚ j'.left 0) (b + 1)).app (op ⊤)) h')
    · exact (map_zero (pullSection (cochainPullback f.left) (b + 1) (q + 1))).symm

variable {j}

/-- The sections of `R j_* ℚ` in the lower step over an open set are those that vanish over it. -/
theorem mem_globalSections_derivedImage_iff {V : Opens j.right} {n : ℕ}
    {a : ∀ q, (derivedImage j q).obj (op ⊤)} :
    a ∈ (globalSections (derivedImageCoboundary j) (derivedImageCoboundary_comp j)
      coarseSteps).P V n (-1) ↔ (∀ q : ℕ, (q : ℤ) ≠ n → a q = 0) ∧
        (derivedImage j n).map (homOfLE (le_top : V ≤ ⊤)).op (a n) = 0 := by
  rw [mem_globalSections_neg_one_iff, forall_and]
  refine and_congr_right fun ha => ⟨fun h => funext fun y => ?_, fun h q x hx => ?_⟩
  · exact (germAt_eq_zero_iff.1 (germAt_eq_zero_of_pushforward (h n (j.hom y.1) y.2))).self_of_nhds
  · obtain rfl | hq := eq_or_ne q n
    · exact ((derivedImage j q).germ_res_apply (homOfLE le_top) x hx (a q)).symm.trans
        ((congrArg _ h).trans (map_zero _))
    · rw [ha q (mod_cast hq), map_zero]

/-- On a locally contractible space the constants and the singular cochains have the same cohomology
over open sets. -/
theorem isLocalQuasiIso_constantsHom (hU : LocallyContractibleSpace j.left) :
    (constantsHom j).IsLocalQuasiIso 0 := by
  refine LocalComplex.Hom.isLocalQuasiIso_of_isOpen fun V hV => ?_
  let W : Opens j.left := (Opens.map j.hom).obj ⟨V, hV⟩
  let F := globalSections (derivedImageCoboundary j) (derivedImageCoboundary_comp j) coarseSteps
  let L := sectionsOver W (cochainPresheafD_comp j.left)
  let ρ (q : ℕ) := (derivedImage j q).map (homOfLE (le_top : ⟨V, hV⟩ ≤ ⊤)).op
  have hρ (q : ℕ) : Function.Surjective (ρ q) := surjective_discontinuous_map W
  have hF {n : ℤ} {a : F.A} : a ∈ F.P V n 0 ↔ ∀ q : ℕ, (q : ℤ) ≠ n → a q = 0 :=
    mem_globalSections_zero_iff
  have hF' {n : ℕ} {a : F.A} : a ∈ F.P V n (-1) ↔ (∀ q : ℕ, (q : ℤ) ≠ n → a q = 0) ∧
    ρ n (a n) = 0 := mem_globalSections_derivedImage_iff (V := ⟨V, hV⟩)
  have hL {n m : ℤ} {v : L} : v ∈ L.weight n m ↔
    (∀ b q : ℕ, (b + q : ℤ) ≠ n → v b q = 0) ∧ (m < 0 → v = 0) := FilteredComplex.mem_ofDegree
  have hd (n : ℕ) (a : F.A) : (godementCoboundary (constantPresheaf j.left) (n + 1)).app (op W)
      (ρ n (a n)) = ρ (n + 1) (F.d a (n + 1)) :=
    NatTrans.naturality_apply (derivedImageCoboundary j n) (homOfLE le_top).op (a n)
  let ψ : FilteredComplex.Hom (F.sectionComplex V) L :=
    { toFun := (restrictHom W _).toFun.comp (constantsHom j).f
      map_d' := fun a => (congrArg _ ((constantsHom j).f_d a)).trans ((restrictHom W _).map_d _)
      map_mem' := fun ha => (restrictHom W _).map_mem ((constantsHom j).f_mem ha) }
  have hψ {n : ℕ} {a : F.A} (ha : a ∈ F.P V n 0) :
      ψ a = Pi.single n (Pi.single 0 (constantGerms (X := j.left) W (ρ n (a n)))) := by
    funext b q
    obtain rfl | hb := eq_or_ne b n
    · rw [Pi.single_eq_same]
      rcases q with _ | q <;> rfl
    · rw [Pi.single_eq_of_ne hb]
      rcases q with _ | q
      · exact (congrArg (constantGerms (X := j.left) W) ((congrArg (ρ b)
          (hF.1 ha b (mod_cast hb))).trans (map_zero (ρ b).hom))).trans (map_zero _)
      · rfl
  have hlift (n : ℕ) (s : (godement (constantPresheaf j.left) (n + 1)).obj (op W)) :
      ∃ a ∈ F.P V n 0, ρ n (a n) = s := by
    obtain ⟨r, rfl⟩ := hρ n s
    exact ⟨Pi.single n r, hF.2 fun q hq => Pi.single_eq_of_ne (mod_cast hq) _,
      congrArg (ρ n) (Pi.single_eq_same _ _)⟩
  refine (bijectiveBetween_restrictHom W _).of_comp_left (h := ψ)
    ⟨fun n a ha h => ?_, fun n v hv => ?_⟩ fun _ => rfl
  · obtain ⟨u, hu, h⟩ := FilteredComplex.mem_coboundaries.1 h
    rcases lt_or_ge n 0 with hn | hn
    · rw [show a = 0 from funext fun q => hF.1 ha.1 q (by omega)]
      exact zero_mem _
    lift n to ℕ using hn
    have h := (hψ ha.1).symm.trans (sub_eq_zero.1 ((hL.1 h).2 (by decide)))
    rcases n with _ | n
    · rw [show u = 0 from funext fun b => funext fun q => (hL.1 hu).1 b q (by omega), map_zero] at h
      exact FilteredComplex.mem_coboundaries_of_weight (hF'.2 ⟨hF.1 ha.1,
        constantGerms_injective W ((congrFun (congrFun h 0) 0).trans (map_zero _).symm)⟩)
    · obtain ⟨s, hs⟩ := exists_godementCoboundary_eq_of_sectionsD hU
        (fun b q hbq => (hL.1 hu).1 b q (by omega)) h
      obtain ⟨r, hr, rfl⟩ := hlift n s
      exact FilteredComplex.mem_coboundaries.2 ⟨r, by simpa using hr, hF'.2
        ⟨hF.1 (sub_mem ha.1 (F.d_mem hr)), (map_sub (ρ (n + 1)).hom _ _).trans
          (sub_eq_zero.2 (hs.symm.trans (hd n r)))⟩⟩
  · rcases lt_or_ge n 0 with hn | hn
    · rw [show v = 0 from funext fun b => funext fun q => (hL.1 hv.1).1 b q (by omega)]
      exact ⟨0, zero_mem _, by simp [zero_mem]⟩
    lift n to ℕ using hn
    obtain ⟨s, u, hs, hu, rfl⟩ := exists_eq_constantGerms_add_sectionsD hU
      (fun b q h => (hL.1 hv.1).1 b q (mod_cast h)) ((hL.1 hv.2).2 (by decide))
    obtain ⟨r, hr, rfl⟩ := hlift n s
    refine ⟨r, ⟨hr, hF'.2 ⟨hF.1 (F.d_mem hr), (hd n r).symm.trans hs⟩⟩, ?_⟩
    rw [hψ hr, add_sub_cancel_left]
    exact FilteredComplex.mem_coboundaries.2 ⟨u, hL.2 ⟨fun b q h => hu b q (by omega), by simp⟩,
      hL.2 ⟨fun b q _ => congrFun (congrFun (sub_self (L.d u)) b) q, fun _ => sub_self (L.d u)⟩⟩

/-- On a locally contractible space **the constants as singular cochains** are a local
quasi-isomorphism, with the canonical truncations. -/
theorem isLocalQuasiIso_constantsToCochains (hU : LocallyContractibleSpace j.left) (m : ℤ) :
    (constantsToCochains.app j).IsLocalQuasiIso m :=
  (isLocalQuasiIso_constantsHom hU).truncate m

end FurtherNotions.DeligneWeight

end
