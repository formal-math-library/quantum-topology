/-
Reversed components of framed links and the shells between them.
-/
import Canon.Lasagna.SphereProduct.Proofs.CapCup.ExactHomology
import Canon.Lasagna.SphereProduct.Proofs.CapCup.FramedShells

/-!
# Reversed components of framed links

Reversing components of a drawn link gives an isomorphism between the homologies of the mirrors,
with any framings.  Up to one sign for each cobordism it commutes with the shells of cobordisms that
have the same points, and it carries the kernel of one shell into the image of another if it does so
on the Khovanov homologies of the diagrams.

## Main results

* `Lasagna.DrawnRecord.flipSumEquiv`: the flips of all degrees together are an isomorphism.
* `Lasagna.Theory.IsKhRTwo.exists_framedFlips`: the isomorphisms of framed links.
-/

open CategoryTheory
open scoped DirectSum TensorProduct

noncomputable section

namespace Lasagna

/-- Isomorphisms of the members of two families, with the degree moved, give one of the sums. -/
theorem bijective_toModule_add {k : Type*} [CommRing k] {V W : ℤ → Type*}
    [∀ h, AddCommGroup (V h)] [∀ h, Module k (V h)] [∀ h, AddCommGroup (W h)]
    [∀ h, Module k (W h)] (d : ℤ) (e : ∀ h, V h ≃ₗ[k] W (h + d)) :
    Function.Bijective (DirectSum.toModule k ℤ (⨁ h, W h) fun h =>
      (DirectSum.lof k ℤ W (h + d)).comp (e h).toLinearMap) := by
  set f := DirectSum.toModule k ℤ (⨁ h, W h) fun h =>
    (DirectSum.lof k ℤ W (h + d)).comp (e h).toLinearMap with hf
  have hlof : ∀ h x, f (DirectSum.lof k ℤ V h x) = DirectSum.lof k ℤ W (h + d) (e h x) :=
    fun h x => DirectSum.toModule_lof k h x
  have key : ∀ h v, f v (h + d) = e h (v h) := fun h v => by
    induction v using DirectSum.induction_on with
    | zero => simp
    | add v w hv hw => rw [map_add, DirectSum.add_apply, hv, hw, DirectSum.add_apply, map_add]
    | of h' x =>
      rw [← DirectSum.lof_eq_of k, hlof]
      rcases eq_or_ne h' h with rfl | hne
      · rw [DirectSum.lof_apply, DirectSum.lof_apply]
      · rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (by omega),
          DirectSum.of_eq_of_ne _ _ _ hne.symm, map_zero]
  refine ⟨(injective_iff_map_eq_zero f).2 fun v hv => DFinsupp.ext fun h => (e h).injective ?_,
    fun w => ?_⟩
  · exact (key h v).symm.trans (by rw [hv]; simp)
  · induction w using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero f⟩
    | add v w hv hw =>
      obtain ⟨a, rfl⟩ := hv
      obtain ⟨b, rfl⟩ := hw
      exact ⟨a + b, map_add f a b⟩
    | of h' y =>
      obtain ⟨h, rfl⟩ : ∃ h, h' = h + d := ⟨h' - d, by omega⟩
      exact ⟨DirectSum.lof k ℤ V h ((e h).symm y), by
        rw [hlof, LinearEquiv.apply_symm_apply, DirectSum.lof_eq_of]⟩

namespace DrawnRecord

variable {so : StateOrders} {k : Type} [CommRing k] {X Y : DrawnRecord}
  {a : Fin X.frame.n → Bool} {b : Fin Y.frame.n → Bool}

/-- **The flips of all degrees together are an isomorphism.** -/
def flipSumEquiv (X : DrawnRecord) (a : Fin X.frame.n → Bool) (so : StateOrders) (k : Type)
    [CommRing k] : (⨁ h, k ⊗[ℤ] khTotal so X.diagram h) ≃ₗ[k]
      ⨁ h, k ⊗[ℤ] khTotal so (X.flipRecord a).diagram h :=
  LinearEquiv.ofBijective (X.flipSum a so k)
    (bijective_toModule_add (W := fun h => k ⊗[ℤ] khTotal so (X.flipRecord a).diagram h)
      (-X.flipShift a) (X.flipEquiv a so k))

/-- **Cobordisms with the same points** commute with the flips up to one sign. -/
theorem exists_sign_khMapSum_flipSum (S : Knot.LinkCobordism X.link Y.link)
    (S' : Knot.LinkCobordism (X.flipRecord a).link (Y.flipRecord b).link)
    (hcar : S'.carrier = S.carrier) : ∃ c : k, (c = 1 ∨ c = -1) ∧ ∀ z,
      khMapSum so k (X := X.flipRecord a) (Y := Y.flipRecord b) S' (X.flipSum a so k z) =
        c • Y.flipSum b so k (khMapSum so k S z) := by
  obtain ⟨hd, c, hc⟩ := isFlipBlind (so := so) S a b S' hcar
  have hc' : ∀ r r' (hX : X.flipShift a + r = r') (hY : Y.flipShift b + r = r'),
      (X.flipIso a so r r' hX).inv ≫ khMap so (X.flipRecord a) (Y.flipRecord b) S' r =
        (c : ℤ) • (khMap so X Y S r' ≫ (Y.flipIso b so r r' hY).inv) := fun r r' hX hY => by
    rw [Iso.inv_comp_eq, Preadditive.comp_zsmul, ← Category.assoc, ← Preadditive.zsmul_comp,
      Iso.eq_comp_inv]
    exact hc r r' hX hY
  refine ⟨((c : ℤ) : k), ?_, fun z => ?_⟩
  · rcases Int.units_eq_one_or c with rfl | rfl <;> simp
  suffices h : khMapSum so k (X := X.flipRecord a) (Y := Y.flipRecord b) S' ∘ₗ X.flipSum a so k =
      ((c : ℤ) : k) • (Y.flipSum b so k ∘ₗ khMapSum so k S) from LinearMap.congr_fun h z
  refine DirectSum.linearMap_ext k fun h => LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, khMapSum, DirectSum.lmap_lof]
  rw [flipSum, flipSum, DirectSum.toModule_lof, DirectSum.toModule_lof, LinearMap.comp_apply,
    LinearMap.comp_apply, DirectSum.lmap_lof]
  have main : (khMap so (X.flipRecord a) (Y.flipRecord b) S' (h + -X.flipShift a)).hom.baseChange k
      (X.flipEquiv a so k h z) = ((c : ℤ) : k) •
        (Y.flipIso b so (h + -X.flipShift a) h (by omega)).inv.hom.baseChange k
          ((khMap so X Y S h).hom.baseChange k z) := by
    have e : ∀ {M₁ M₂ M₃ : ModuleCat.{0} ℤ} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) (w : k ⊗[ℤ] M₁),
        g.hom.baseChange k (f.hom.baseChange k w) = (f ≫ g).hom.baseChange k w := fun f g w =>
      (LinearMap.congr_fun (LinearMap.baseChange_comp _ _) w).symm
    refine (e _ (khMap so (X.flipRecord a) (Y.flipRecord b) S' (h + -X.flipShift a)) z).trans ?_
    refine Eq.trans ?_ (congrArg (((c : ℤ) : k) • ·) (e (khMap so X Y S h)
      (Y.flipIso b so (h + -X.flipShift a) h (by omega)).inv z).symm)
    rw [hc' _ _ (by omega) (by omega), ModuleCat.hom_zsmul]
    generalize (khMap so X Y S h ≫ _).hom = f
    exact (LinearMap.congr_fun (map_zsmul (AddMonoidHom.mk'
      (fun f : khTotal so X.diagram h →ₗ[ℤ] khTotal so (Y.flipRecord b).diagram
        (h + -X.flipShift a) => f.baseChange k) LinearMap.baseChange_add) (c : ℤ) f) z).trans
      (Int.cast_smul_eq_zsmul k _ _).symm
  have cast : ∀ (d₁ d₂ : ℤ) (h₁ : Y.flipShift b + (h + -d₁) = h)
      (h₂ : Y.flipShift b + (h + -d₂) = h) (w : k ⊗[ℤ] khTotal so Y.diagram h), d₁ = d₂ →
      DirectSum.lof k ℤ (fun h => k ⊗[ℤ] khTotal so (Y.flipRecord b).diagram h) (h + -d₁)
          ((Y.flipIso b so (h + -d₁) h h₁).inv.hom.baseChange k w) =
        DirectSum.lof k ℤ (fun h => k ⊗[ℤ] khTotal so (Y.flipRecord b).diagram h) (h + -d₂)
          ((Y.flipIso b so (h + -d₂) h h₂).inv.hom.baseChange k w) := by
    rintro d₁ _ _ _ _ rfl
    rfl
  refine (congrArg _ main).trans ?_
  rw [map_smul]
  exact congrArg (((c : ℤ) : k) • ·) (cast _ _ _ _ _ hd)

end DrawnRecord

/-- **Reversed components of links with any framings.**  The homologies of the mirror of a drawn
link and of that of the link with the components `a` reversed are isomorphic, shells of cobordisms
with the same points commute with the isomorphisms up to one sign, and the isomorphisms carry the
kernel of one shell into the image of another if they do so on the Khovanov homologies. -/
theorem Theory.IsKhRTwo.exists_framedFlips {k : Type} [Field k] [CharZero k] {A : Theory.{0} k 2}
    (hA : A.IsKhRTwo) (so : StateOrders) :
    ∃ Θ : ∀ (X : DrawnRecord) (a : Fin X.frame.n → Bool) (K K' : SphereLink),
        IsFramedMirror K X.link → IsFramedMirror K' (X.flipRecord a).link →
          ((⨁ p, A.space K p) ≃ₗ[k] ⨁ p, A.space K' p),
      (∀ (X Y : DrawnRecord) (a : Fin X.frame.n → Bool) (b : Fin Y.frame.n → Bool)
        (K M K' M' : SphereLink) (hK : IsFramedMirror K X.link) (hM : IsFramedMirror M Y.link)
        (hK' : IsFramedMirror K' (X.flipRecord a).link)
        (hM' : IsFramedMirror M' (Y.flipRecord b).link) (S : Knot.LinkCobordism X.link Y.link)
        (S' : Knot.LinkCobordism (X.flipRecord a).link (Y.flipRecord b).link)
        (E : Diagram (fun _ : Unit => K) M) (E' : Diagram (fun _ : Unit => K') M'),
        S'.carrier = S.carrier → E.IsShellOf S → E'.IsShellOf S' → ∃ s : k, (s = 1 ∨ s = -1) ∧
          ∀ v, A.totalMap E' (Θ X a K K' hK hK' v) = s • Θ Y b M M' hM hM' (A.totalMap E v)) ∧
      ∀ (X Y Z : DrawnRecord) (a : Fin X.frame.n → Bool) (K K' J W : SphereLink)
        (hK : IsFramedMirror K X.link) (hK' : IsFramedMirror K' (X.flipRecord a).link)
        (_ : IsFramedMirror J Y.link) (_ : IsFramedMirror W Z.link)
        (S₁ : Knot.LinkCobordism X.link Y.link)
        (S₂ : Knot.LinkCobordism Z.link (X.flipRecord a).link)
        (E₁ : Diagram (fun _ : Unit => K) J) (E₂ : Diagram (fun _ : Unit => W) K'),
        E₁.IsShellOf S₁ → E₂.IsShellOf S₂ →
        (∀ r r' (hr : X.flipShift a + r = r') (x : khTotal so X.diagram r'),
          (DrawnRecord.khMap so X Y S₁ r').hom x = 0 → ∃ n : ℤ, n ≠ 0 ∧ ∃ z,
            (DrawnRecord.khMap so Z (X.flipRecord a) S₂ r).hom z =
              n • (X.flipIso a so r r' hr).inv.hom x) →
        ∀ v, A.totalMap E₁ v = 0 → Θ X a K K' hK hK' v ∈ LinearMap.range (A.totalMap E₂) := by
  obtain ⟨κ, hκ⟩ := hA.exists_readings so
  refine ⟨fun X a K K' hK hK' => (κ X K hK).trans
    ((X.flipSumEquiv a so k).trans (κ (X.flipRecord a) K' hK').symm), ?_, ?_⟩
  · intro X Y a b K M K' M' hK hM hK' hM' S S' E E' hcar hE hE'
    obtain ⟨s, hs, h⟩ := hκ X Y K M hK hM S E hE
    obtain ⟨s', hs', h'⟩ := hκ (X.flipRecord a) (Y.flipRecord b) K' M' hK' hM' S' E' hE'
    obtain ⟨c, hc, hcS⟩ := DrawnRecord.exists_sign_khMapSum_flipSum (so := so) (k := k) S S' hcar
    have hss : s * s = 1 := by rcases hs with rfl | rfl <;> simp
    refine ⟨s' * c * s, ?_, fun v => (κ (Y.flipRecord b) M' hM').injective ?_⟩
    · rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> rcases hc with rfl | rfl <;> simp
    have e : DrawnRecord.khMapSum so k S (κ X K hK v) = s • κ Y M hM (A.totalMap E v) := by
      rw [h, smul_smul, hss, one_smul]
    rw [h', map_smul]
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    refine (congrArg (s' • ·) (hcS (κ X K hK v))).trans ?_
    rw [e, map_smul, smul_smul, smul_smul]
    rfl
  · intro X Y Z a K K' J W hK hK' hJ hW S₁ S₂ E₁ E₂ hE₁ hE₂ H v hv
    obtain ⟨s, hs, h⟩ := hκ X Y K J hK hJ S₁ E₁ hE₁
    obtain ⟨s', hs', h'⟩ := hκ Z (X.flipRecord a) W K' hW hK' S₂ E₂ hE₂
    have hss : s' * s' = 1 := by rcases hs' with rfl | rfl <;> simp
    have h0 : DrawnRecord.khMapSum so k S₁ (κ X K hK v) = 0 := by
      have e := h v
      rw [hv, map_zero] at e
      rcases hs with rfl | rfl <;> simpa using e.symm
    obtain ⟨w, hw⟩ := StatementNotions.flipSum_mem_range H h0
    refine ⟨(κ Z W hW).symm (s' • w), (κ (X.flipRecord a) K' hK').injective ?_⟩
    rw [h', LinearEquiv.apply_symm_apply, map_smul, smul_smul, hss, one_smul]
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    exact hw

end Lasagna

end
