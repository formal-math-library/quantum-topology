import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.ClosedSphere
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.ConnectedClasses
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.ConnectedValues
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.HandleExists
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.LegCircles
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.LegSpin
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.OperationImages
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.Realise
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ModelAdjunctions

/-!
# Connected composites are separated

A monoidal functor from a rotating Frobenius structure to closed framed curves that takes the
circle of degree `q` to the one turned `q - 1` times, turns only the framing under rotations and
is onto the cells into the unit separates connected composites: a handle system on the surface of
one of them gives coordinates to all the others.

## Main results

* `CobordismLow.FramedFrobenius.equiv_of_map_eval_eq`: equal images, equivalent parameters.
* `CobordismLow.FramedFrobenius.OverCircle.equiv_of_map_eval_eq`: the same when the operations lie
  over those of the oriented circle.
-/

open CategoryTheory MonoidalCategory Canon
open Functor.OplaxMonoidal (η)
open scoped Manifold

noncomputable section

namespace CobordismLow

/-- The monoidal category of closed framed 1-bordisms. -/
private abbrev Closed := ((FramedPoints.empty : FramedPoints) ⟶ FramedPoints.empty)

namespace FramedTwoCell

variable {M N : Closed}

/-- Conjugation keeps a trivial oriented class trivial. -/
theorem oriented_conj (e : M ≅ N) {x : N ⟶ N}
    (hx : FramedTwoCell.oriented x = 𝟙 (FramedBordism.oriented N)) :
    FramedTwoCell.oriented (e.hom ≫ x ≫ e.inv) = 𝟙 (FramedBordism.oriented M) := by
  let O := orientedFunctor FramedPoints.empty FramedPoints.empty
  change O.map (e.hom ≫ x ≫ e.inv) = 𝟙 _
  have h : O.map x = 𝟙 _ := hx
  rw [O.map_comp, O.map_comp, h, Category.id_comp, ← O.map_comp, e.hom_inv_id, O.map_id]

/-- Whiskering on the left keeps a trivial oriented class trivial. -/
theorem oriented_whiskerLeft_eq_id {x : M ⟶ M}
    (hx : FramedTwoCell.oriented x = 𝟙 (FramedBordism.oriented M)) (L : Closed) :
    FramedTwoCell.oriented (L ◁ x) = 𝟙 (FramedBordism.oriented (L ⊗ M : Closed)) := by
  let O := orientedFunctor FramedPoints.empty FramedPoints.empty
  have h1 : FramedTwoCell.oriented (𝟙 M : M ⟶ M) = 𝟙 (FramedBordism.oriented M) := O.map_id M
  refine ((oriented_whiskerLeft L x).trans ?_).trans (O.map_id (L ⊗ M : Closed))
  rw [hx, ← h1]
  exact (oriented_whiskerLeft L (𝟙 M)).symm.trans (by rw [Bicategory.whiskerLeft_id]; rfl)

/-- Whiskering on the right keeps a trivial oriented class trivial. -/
theorem oriented_whiskerRight_eq_id {x : M ⟶ M}
    (hx : FramedTwoCell.oriented x = 𝟙 (FramedBordism.oriented M)) (L : Closed) :
    FramedTwoCell.oriented (x ▷ L) = 𝟙 (FramedBordism.oriented (M ⊗ L : Closed)) := by
  let O := orientedFunctor FramedPoints.empty FramedPoints.empty
  have h1 : FramedTwoCell.oriented (𝟙 M : M ⟶ M) = 𝟙 (FramedBordism.oriented M) := O.map_id M
  refine ((oriented_whiskerRight x L).trans ?_).trans (O.map_id (M ⊗ L : Closed))
  rw [hx, ← h1]
  exact (oriented_whiskerRight (𝟙 M) L).symm.trans (by rw [Bicategory.id_whiskerRight]; rfl)

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (Φ : C ⥤ Closed) [Φ.Monoidal]

/-- Classes over one oriented class have one oriented class. -/
theorem Underlies.oriented_eq {X Y : FramedPoints} {X' Y' : Canon.BordismPoints ℤˣ}
    {P Q : FramedBordism X Y} {A B : Canon.MooreBordism X' Y'} {η η' : P ⟶ Q} {θ : A ⟶ B}
    (h : FramedTwoCell.Underlies η θ) (h' : FramedTwoCell.Underlies η' θ) :
    FramedTwoCell.oriented η = FramedTwoCell.oriented η' := by
  obtain rfl := X.eq_orientedPoints h.source.source
  obtain rfl := Y.eq_orientedPoints h.source.target
  obtain rfl := h.source.eq
  obtain rfl := h.target.eq
  exact h.eq_oriented.symm.trans h'.eq_oriented

/-- The image of a morphism whiskered on the left has a trivial oriented class if the image has. -/
theorem oriented_map_whiskerLeft_eq_id {A : C} {f : A ⟶ A}
    (hf : FramedTwoCell.oriented (Φ.map f) = 𝟙 (FramedBordism.oriented (Φ.obj A))) (Z : C) :
    FramedTwoCell.oriented (Φ.map (Z ◁ f)) = 𝟙 (FramedBordism.oriented (Φ.obj (Z ⊗ A))) := by
  rw [Functor.Monoidal.map_whiskerLeft]
  exact oriented_conj (Functor.Monoidal.μIso Φ Z A).symm (oriented_whiskerLeft_eq_id hf (Φ.obj Z))

/-- The image of a morphism whiskered on the right has a trivial oriented class if the image
has. -/
theorem oriented_map_whiskerRight_eq_id {A : C} {f : A ⟶ A}
    (hf : FramedTwoCell.oriented (Φ.map f) = 𝟙 (FramedBordism.oriented (Φ.obj A))) (Z : C) :
    FramedTwoCell.oriented (Φ.map (f ▷ Z)) = 𝟙 (FramedBordism.oriented (Φ.obj (A ⊗ Z))) := by
  rw [Functor.Monoidal.map_whiskerRight]
  exact oriented_conj (Functor.Monoidal.μIso Φ A Z).symm (oriented_whiskerRight_eq_id hf (Φ.obj Z))

end FramedTwoCell

namespace FramedFrobenius

open FramedTwoCell FramedModel

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  (F : FramedFrobenius C) (Φ : C ⥤ Closed) [Φ.Monoidal]

/-- The rotations of a leg are the powers of one automorphism of the legs. -/
theorem exists_aut_legSpin : ∀ (ps : List ℤ) (i : Fin ps.length),
    ∃ σ : Aut (F.legsObj ps), ∀ n : ℤ, (σ ^ n).hom = F.legSpin ps i n
  | [], i => i.elim0
  | p :: ps, i => by
    cases i using Fin.cases with
    | zero =>
      refine ⟨(tensorRight (F.legsObj ps)).mapAut _ (F.rot p), fun n ↦ ?_⟩
      rw [← map_zpow]
      rfl
    | succ j =>
      obtain ⟨σ, hσ⟩ := exists_aut_legSpin ps j
      refine ⟨(tensorLeft (F.X p)).mapAut _ σ, fun n ↦ ?_⟩
      rw [← map_zpow]
      change F.X p ◁ (σ ^ n).hom = F.X p ◁ F.legSpin ps j n
      rw [hσ]

/-- The standard circles are the images of the legs. -/
theorem nonempty_circlesIso (i : ∀ q, Nonempty (Φ.obj (F.X q) ≅ circleTurn (q - 1))) :
    ∀ ps : List ℤ,
      Nonempty ((composeList circleTurn (ps.map (· - 1)) : Closed) ≅ Φ.obj (F.legsObj ps))
  | [] => ⟨Functor.Monoidal.εIso Φ⟩
  | p :: ps => by
    obtain ⟨e⟩ := nonempty_circlesIso i ps
    obtain ⟨j⟩ := i p
    exact ⟨tensorIso j.symm e ≪≫ Functor.Monoidal.μIso Φ (F.X p) (F.legsObj ps)⟩

variable {F Φ}

/-- A rotation of a leg turns only the framing of the image, if the rotations of circles do. -/
theorem oriented_map_legSpin
    (hrot : ∀ q, FramedTwoCell.oriented (Φ.map (F.rot q).hom) =
      𝟙 (FramedBordism.oriented (Φ.obj (F.X q)))) :
    ∀ (ps : List ℤ) (i : Fin ps.length), FramedTwoCell.oriented (Φ.map (F.legSpin ps i 1)) =
      𝟙 (FramedBordism.oriented (Φ.obj (F.legsObj ps)))
  | [], i => i.elim0
  | p :: ps, i => by
    cases i using Fin.cases with
    | zero =>
      change FramedTwoCell.oriented (Φ.map (F.spin p 1 ▷ F.legsObj ps)) = _
      rw [F.spin_one]
      exact oriented_map_whiskerRight_eq_id Φ (hrot p) _
    | succ j => exact oriented_map_whiskerLeft_eq_id Φ (oriented_map_legSpin hrot ps j) _

/-- Connected composites of one handle with legs of degree zero have a rotation in the middle. -/
theorem exists_middle_eval (ps : List ℤ)
    (hrot : ∀ q, FramedTwoCell.oriented (Φ.map (F.rot q).hom) =
      𝟙 (FramedBordism.oriented (Φ.obj (F.X q))))
    {M : Closed} (e : M ≅ Φ.obj (F.legsObj ps)) (hs : 2 * (1 : ℤ) + ps.sum = 2) :
    ∃ (S₀ : FramedTwoBordism M (𝟙_ Closed)) (h₀ : S₀.toSurface.orientation.Space → ℂ)
      (hh₀ : IsCircleMap h₀),
      e.hom ≫ Φ.map (F.eval ps ⟨[(0, -1)], 0⟩ hs) ≫ η Φ = FramedTwoCell.mk S₀ ∧
        ∀ d : ℤ, e.hom ≫ Φ.map (F.eval ps ⟨[(0, d)], 0⟩ hs) ≫ η Φ =
          FramedTwoCell.mk (S₀.reframe (h₀ * h₀ ^ d) (hh₀.mul (hh₀.zpow d))) := by
  set A := F.legsMul ps 0 ≫ eqToHom (congrArg F.X (by simp : ps.sum = 2 * (0 : ℤ) + ps.sum)) ≫
    (λ_ _).inv ≫ (F.pair (show (0 : ℤ) + 1 + (1 - 0) = 2 by norm_num) ▷ _)
  set B := ((F.mul (show (0 : ℤ) + 1 + (1 - 0) = 2 by norm_num)) ▷ F.X (2 * (0 : ℤ) + ps.sum)) ≫
    F.mul (show 2 + (2 * (0 : ℤ) + ps.sum) = 2 by omega) ≫ F.counit
  set σ : Aut ((F.X (0 + 1) ⊗ F.X (1 - 0)) ⊗ F.X (2 * (0 : ℤ) + ps.sum)) :=
    (tensorRight _).mapAut _ ((tensorRight (F.X (1 - 0))).mapAut _ (F.rot (0 + 1)))
  have hσ : FramedTwoCell.oriented (Φ.mapAut _ σ).hom = 𝟙 (FramedBordism.oriented (Φ.obj _)) :=
    oriented_map_whiskerRight_eq_id Φ (oriented_map_whiskerRight_eq_id Φ (hrot _) _) _
  obtain ⟨S₀, h₀, hh₀, hS₀, hpow⟩ :=
    FramedTwoBordism.exists_middleTurn (Φ.mapAut _ σ) hσ (e.hom ≫ Φ.map A) (Φ.map B ≫ η Φ)
  have heval : ∀ d : ℤ, e.hom ≫ Φ.map (F.eval ps ⟨[(0, d)], 0⟩ hs) ≫ η Φ =
      (e.hom ≫ Φ.map A) ≫ (Φ.mapAut _ σ ^ (d + 1)).hom ≫ (Φ.map B ≫ η Φ) := fun d ↦ by
    rw [← map_zpow, ← map_zpow, ← map_zpow]
    change _ = _ ≫ Φ.map ((F.spin (0 + 1) (d + 1) ▷ F.X (1 - 0)) ▷ _) ≫ _
    simp [A, B, eval, handlesMul, leftMul, handle, comp_whiskerRight]
  refine ⟨S₀, h₀, hh₀, ?_, fun d ↦ ?_⟩
  · rw [heval, ← hS₀, show (-1 : ℤ) + 1 = 0 by norm_num, zpow_zero]
    exact congrArg _ (Category.id_comp _)
  · rw [heval, hpow]
    exact S₀.mk_reframe_congr _ _ (funext fun p ↦ by
      simp only [Pi.mul_apply, Pi.pow_apply]
      rw [zpow_add_one₀ (hh₀.ne_zero p)]
      exact _root_.mul_comm _ _)

variable (F Φ) in
/-- A functor onto the cells into the unit, with standard circles as legs and rotations turning
only the framings, separates connected composites. -/
theorem equiv_of_map_eval_eq (circle : ∀ q, Nonempty (Φ.obj (F.X q) ≅ circleTurn (q - 1)))
    (hrot : ∀ q, FramedTwoCell.oriented (Φ.map (F.rot q).hom) =
      𝟙 (FramedBordism.oriented (Φ.obj (F.X q))))
    (hcon : ∀ (ps : List ℤ) (x : HandleMoves.Params (Fin ps.length))
      (hx : 2 * (x.handles.length : ℤ) + ps.sum = 2),
      HasConnectedRep (Φ.map (F.eval ps x hx) ≫ η Φ))
    (hforest : ∀ (qs : List ℤ) (f : F.legsObj qs ⟶ 𝟙_ C), ∃ T : Forest qs, T.value F = f)
    (hsurj : ∀ qs, Function.Surjective (Φ.map : (F.legsObj qs ⟶ 𝟙_ C) → _))
    (ps : List ℤ) (x y : HandleMoves.Params (Fin ps.length))
    (hx : 2 * (x.handles.length : ℤ) + ps.sum = 2) (hy : 2 * (y.handles.length : ℤ) + ps.sum = 2)
    (hxy : Φ.map (F.eval ps x hx) = Φ.map (F.eval ps y hy)) :
    HandleMoves.Equiv ps.get x y := by
  obtain ⟨e⟩ := nonempty_circlesIso F Φ circle ps
  set M : Closed := composeList circleTurn (ps.map (· - 1))
  -- the value on parameters of another genus does not matter
  set E : HandleMoves.Params (Fin ps.length) → (M ⟶ 𝟙_ Closed) := fun z ↦
    if h : 2 * (z.handles.length : ℤ) + ps.sum = 2 then e.hom ≫ Φ.map (F.eval ps z h) ≫ η Φ
    else e.hom ≫ Φ.map (F.eval ps x hx) ≫ η Φ
  have hE : ∀ (z : HandleMoves.Params (Fin ps.length))
      (h : 2 * (z.handles.length : ℤ) + ps.sum = 2), E z = e.hom ≫ Φ.map (F.eval ps z h) ≫ η Φ :=
    fun z h ↦ dif_pos h
  have hE' : ∀ (z : HandleMoves.Params (Fin ps.length)),
      ¬2 * (z.handles.length : ℤ) + ps.sum = 2 → E z = e.hom ≫ Φ.map (F.eval ps x hx) ≫ η Φ :=
    fun z h ↦ dif_neg h
  clear_value E
  have hsum : ∀ {z : HandleMoves.Params (Fin ps.length)}, z.handles.length = x.handles.length →
      2 * (z.handles.length : ℤ) + ps.sum = 2 := fun {z} hz ↦ hz.symm ▸ hx
  have hconE : ∀ (z : HandleMoves.Params (Fin ps.length)), z.handles.length = x.handles.length →
      HasConnectedRep (E z) := fun z hz ↦ hE z (hsum hz) ▸ (hcon ps z _).iso_comp e
  -- the surface; one with a turn in the middle for one handle and legs of degree zero
  obtain ⟨S, hS, hmid⟩ : ∃ S : FramedTwoBordism M (𝟙_ Closed), IsConnected S.toSurface.carrier ∧
      (x.handles.length = 1 → (∀ i, ps.get i = 0) → ∃ (h₂ h₀ : S.toSurface.orientation.Space → ℂ)
        (hh₂ : IsCircleMap h₂) (hh₀ : IsCircleMap h₀), ∀ d : ℤ,
          E ⟨[(0, d)], 0⟩ = FramedTwoCell.mk (S.reframe (h₂ * h₀ ^ d) (hh₂.mul (hh₀.zpow d)))) := by
    by_cases h1 : x.handles.length = 1
    · obtain ⟨S₀, h₀, hh₀, hS₀, hd⟩ := exists_middle_eval ps hrot e (by omega)
      have hlen : ∀ d, (⟨[(0, d)], 0⟩ : HandleMoves.Params (Fin ps.length)).handles.length =
          x.handles.length := fun d ↦ h1.symm
      refine ⟨S₀, hasConnectedRep_mk_iff.1 ?_, fun _ _ ↦
        ⟨h₀, h₀, hh₀, hh₀, fun d ↦ (hE _ (hsum (hlen d))).trans (hd d)⟩⟩
      rw [← hS₀, ← hE _ (hsum (hlen (-1)))]
      exact hconE _ (hlen (-1))
    · obtain ⟨S, -, hS⟩ := hconE x rfl
      exact ⟨S, hS, fun h ↦ absurd h h1⟩
  -- the capping and the handle system
  have hlen : (ps.map (· - 1)).length = ps.length := List.length_map _
  obtain ⟨C', -, hdeg'⟩ := exists_capping_composeList carrier_tensorUnit S
  obtain ⟨K, hdeg⟩ : ∃ K : EndCapping S.toSurface.orientation.Space (Fin ps.length),
      ∀ (g m : ℕ) (b : Fin g → ℝ × ℝ → S.toSurface.orientation.Space) (P : CutChart K b m),
        (∀ i, IsAnnularBand (𝓡 2) (b i)) → P.IsPositive S.toSurface.coframe →
        ∀ i : Fin ps.length, P.HasDegree S.toSurface.coframe (.inr i) (ps.get i) := by
    have key : ∀ {n : ℕ} (hn : n = ps.length)
        (K : EndCapping S.toSurface.orientation.Space (Fin n)),
        (∀ (g m : ℕ) (b : Fin g → ℝ × ℝ → S.toSurface.orientation.Space) (P : CutChart K b m),
          (∀ i, IsAnnularBand (𝓡 2) (b i)) → P.IsPositive S.toSurface.coframe →
          ∀ i, P.HasDegree S.toSurface.coframe (.inr i) (ps.get (Fin.cast hn i))) →
        ∃ K : EndCapping S.toSurface.orientation.Space (Fin ps.length),
          ∀ (g m : ℕ) (b : Fin g → ℝ × ℝ → S.toSurface.orientation.Space) (P : CutChart K b m),
            (∀ i, IsAnnularBand (𝓡 2) (b i)) → P.IsPositive S.toSurface.coframe →
            ∀ i : Fin ps.length, P.HasDegree S.toSurface.coframe (.inr i) (ps.get i) := by
      intro n hn K h
      subst hn
      exact ⟨K, h⟩
    exact key hlen C' fun g m b P hb hP i ↦ by simpa using hdeg' g m b P hb hP i
  have hΘ := S.toSurface.isCoframing_coframe
  have := S.connectedSpace_orientation hS.isPreconnected hS.nonempty
  obtain ⟨g', n, ⟨H⟩, -⟩ := exists_handleSystem K hΘ (K.nonempty_or_not_hasEulerChar_two hΘ)
  have hq : ∀ l, H.chart.HasDegree S.toSurface.coframe (.inr l) (ps.get l) :=
    hdeg _ _ _ H.chart H.isAnnularBand_core (H.isPositive_chart hΘ.isReframingOf_self)
  obtain rfl : g' = x.handles.length := by
    have h := H.sum_add_two_mul_eq_two hΘ hq
    simp only [List.get_eq_getElem, Fin.sum_univ_getElem] at h
    omega
  refine H.equiv_of_cell_eq hq E (fun z w hzw ↦ ?_) (fun z hz ↦ ?_) (fun h hh ↦ ?_)
    (fun h0 i ↦ ?_) hmid rfl (by omega) ?_
  · by_cases h : 2 * (z.handles.length : ℤ) + ps.sum = 2
    · rw [hE z h, hE w (hzw.length_eq ▸ h), F.eval_eq_of_equiv hzw]
    · exact (hE' z h).trans (hE' w (hzw.length_eq ▸ h)).symm
  · obtain ⟨h, hh, he⟩ := H.exists_params_equiv hΘ ps.get z hz
    exact ⟨h, hh, he⟩
  · have hc : HasConnectedRep (FramedTwoCell.mk (S.reframe h hh) : M ⟶ 𝟙_ Closed) :=
      hasConnectedRep_mk_iff.2 hS
    obtain ⟨z, hz, he⟩ :=
      exists_map_eval_eq (fun qs w hw ↦ (hcon qs w hw).hasPoints) (hforest ps) (hsurj ps) e hc
    exact ⟨z, by omega, (hE z hz).trans he⟩
  · obtain ⟨σ, hσ⟩ := F.exists_aut_legSpin ps i
    have hρ : FramedTwoCell.oriented (e.symm.conjAut (Φ.mapAut _ σ)).hom =
        𝟙 (FramedBordism.oriented M) := by
      rw [Iso.conjAut_apply]
      refine oriented_conj e ?_
      change FramedTwoCell.oriented (Φ.map σ.hom) = _
      rw [show σ.hom = F.legSpin ps i 1 by rw [← hσ, zpow_one]]
      exact oriented_map_legSpin hrot ps i
    obtain ⟨h₁, hh₁, hpow⟩ :=
      FramedTwoBordism.exists_collarTurn (e.symm.conjAut (Φ.mapAut _ σ)) hρ S
    refine ⟨h₁, hh₁, fun z h hh m hz hEz ↦ ?_⟩
    have hz' := hsum (hz.trans h0.symm)
    have hρm : (e.symm.conjAut (Φ.mapAut _ σ) ^ m).hom =
        e.hom ≫ Φ.map (F.legSpin ps i m) ≫ e.inv := by
      rw [← map_zpow, ← map_zpow, Iso.conjAut_apply, ← hσ m]
      rfl
    rw [← hpow m h hh, hρm, ← hEz, hE z hz']
    refine (hE ⟨z.handles, z.shift + Pi.single i m⟩ hz').trans ?_
    rw [F.eval_add_single]
    simp
  · rw [hE x hx, hE y hy, hxy]

/-- A functor onto the cells into the unit with the operations over those of the oriented circle
separates connected composites, the standard circles being the images of the legs. -/
theorem OverCircle.equiv_of_map_eval_eq {e : ∀ q, Φ.obj (F.X q) ≅ circleTurn (q - 1)}
    (H : F.OverCircle Φ e)
    (hforest : ∀ (qs : List ℤ) (f : F.legsObj qs ⟶ 𝟙_ C), ∃ T : Forest qs, T.value F = f)
    (hsurj : ∀ qs, Function.Surjective (Φ.map : (F.legsObj qs ⟶ 𝟙_ C) → _))
    (ps : List ℤ) (x y : HandleMoves.Params (Fin ps.length))
    (hx : 2 * (x.handles.length : ℤ) + ps.sum = 2) (hy : 2 * (y.handles.length : ℤ) + ps.sum = 2)
    (hxy : Φ.map (F.eval ps x hx) = Φ.map (F.eval ps y hy)) :
    HandleMoves.Equiv ps.get x y := by
  refine F.equiv_of_map_eval_eq Φ (fun q ↦ ⟨e q⟩) (fun q ↦ ?_) H.hasConnectedRep_eval hforest
    hsurj ps x y hx hy hxy
  have h := oriented_conj (e q) <| ((H.rot q).oriented_eq (.id (H.obj q))).trans
    ((orientedFunctor FramedPoints.empty FramedPoints.empty).map_id _)
  simpa using h

end FramedFrobenius

end CobordismLow
