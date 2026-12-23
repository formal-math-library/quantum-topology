/-
The classes of a degree are spanned by the values of cuts of graphs.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Filtration
import Canon.FiniteTypeFoundations.CylinderLie.YFiltration
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.BraidNaturality
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.FormMap
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.FormSigns

/-!
# The classes of a degree and the values of cuts

The classes of degree `k` of the Y-filtration are spanned by those of single surgeries on the
product. These are forms of braids whose classes are combinations of elements of trees, with
strands cabled and deleted, so they lie in the span of the values of cuts of coloured graphs.

## Main results

* `CylinderLie.rationalClass_mem_of_surgeries`: single surgeries on the product span.
* `CylinderLie.rationalClass_mem_span_cutValue`: so do values of cuts.
-/

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

open Jacobi Jacobi.Diagram ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra ChordRoot CutTree
open Braid

variable {g : ℕ} {T : CongruenceFiltration (Cylinder g)}

/-- The class of a product is in a subspace that has those of the factors. -/
theorem rationalClass_mem_of_rel_mul (k : ℕ+) {V : Submodule ℚ (RationalAssociatedGraded T)}
    {z u y : Cylinder g}
    (hz : T.rel k z 1) (hu : T.rel k u 1) (hy : T.rel k y 1) (h : T.rel ((k : ℕ) + 1) z (u * y))
    (hV : rationalPieceClass T k u hu ∈ V) (hV' : rationalPieceClass T k y hy ∈ V) :
    rationalPieceClass T k z hz ∈ V := by
  have huy : T.rel k (u * y) 1 := by simpa using (T.rel k).mul hu hy
  rw [rationalClass_eq_of_rel T k hz huy h, rationalClass_mul_eq_add T k hu hy huy]
  exact add_mem hV hV'

/-- **The classes of single surgeries on the product span those of the degree**, where surgeries
may be reversed and carried over one another. -/
theorem rationalClass_mem_of_surgeries (hT : IsYFiltration T) (k : ℕ+)
    (hsymm : ∀ (l : ℕ+) {M N : Cobordism g g}, M.IsYkSurgery l N →
      Relation.ReflTransGen (fun a b : CobordismClass g g => ∃ A B : Cobordism g g,
        Quot.mk _ A = a ∧ Quot.mk _ B = b ∧ A.IsYkSurgery l B) (Quot.mk _ N) (Quot.mk _ M))
    (htransfer : ∀ (l m : ℕ+) {M N M' L : Cobordism g g},
      Quot.mk Cobordism.Equivalent M = Quot.mk _ M' → M.IsYkSurgery l N → M'.IsYkSurgery m L →
      ∃ L₁ N₁ : Cobordism g g, Quot.mk Cobordism.Equivalent L₁ = Quot.mk _ L ∧
        L₁.IsYkSurgery l N₁ ∧ YkEquivalent m (Quot.mk _ N) (Quot.mk _ N₁))
    (V : Submodule ℚ (RationalAssociatedGraded T))
    (hV : ∀ (u : Cylinder g) (M D : Cobordism g g), Quot.mk _ M = (1 : Cylinder g).1 →
      Quot.mk _ D = u.1 → M.IsYkSurgery k D → ∀ hu, rationalPieceClass T k u hu ∈ V)
    (x : Cylinder g) (hx : T.rel k x 1) : rationalPieceClass T k x hx ∈ V := by
  have hcyl : ∀ {l : ℕ} {b : CobordismClass g g} (y : Cylinder g), YkEquivalent l y.1 b →
      ∃ z : Cylinder g, z.1 = b := by
    intro l b y hy
    obtain ⟨M, hM, hMc⟩ := y.2
    obtain ⟨N, rfl⟩ := Quot.exists_rep b
    rw [← hM] at hy
    exact ⟨.mk N (hy.isHomologyCylinder hMc), rfl⟩
  have hstep : ∀ {M N : Cobordism g g} (y z : Cylinder g), Quot.mk _ M = y.1 →
      Quot.mk _ N = z.1 → M.IsYkSurgery k N → ∀ (hy : T.rel k y 1) (hz : T.rel k z 1),
        rationalPieceClass T k y hy ∈ V → rationalPieceClass T k z hz ∈ V := by
    intro M N y z hM hN hMN hy hz hyV
    obtain ⟨b, hb⟩ := CongruenceFiltration.Aux.unitsMk_surjective T k (T.unitsMk k y)⁻¹
    have hyb : T.rel ((k : ℕ) + 1) (y * b) 1 :=
      CongruenceFiltration.Aux.unitsMk_eq_iff.1 (by rw [map_mul, hb, mul_inv_cancel, map_one])
    obtain ⟨B, hB⟩ := Quot.exists_rep b.1
    obtain ⟨A, hA⟩ := Cobordism.exists_isComposite B M
    obtain ⟨A', hA'⟩ := Cobordism.exists_isComposite B N
    have hAy : Quot.mk _ A = (y * b).1 := by
      show _ = CobordismClass.comp b.1 y.1
      rw [← hB, ← hM]
      exact (CobordismClass.comp_mk hA).symm
    have hAz : Quot.mk _ A' = (z * b).1 := by
      show _ = CobordismClass.comp b.1 z.1
      rw [← hB, ← hN]
      exact (CobordismClass.comp_mk hA').symm
    obtain ⟨O, D, hO, hOD, hzD⟩ := exists_isYkSurgery_transfer
      (htransfer k ⟨(k : ℕ) + 1, Nat.succ_pos _⟩) (hsymm ⟨(k : ℕ) + 1, Nat.succ_pos _⟩)
      ((hT.2 ⟨(k : ℕ) + 1, Nat.succ_pos _⟩ _ _).1 hyb) hAy (hMN.composite_lower hA hA')
    rw [hAz] at hzD
    obtain ⟨u, hu⟩ := hcyl _ hzD
    have hu1 : T.rel k u 1 := (hT.2 k _ _).2
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨O, D, hO, hu.symm, hOD⟩))
    have hzu : T.rel ((k : ℕ) + 1) (z * b) u :=
      (hT.2 ⟨(k : ℕ) + 1, Nat.succ_pos _⟩ _ _).2
        (show YkEquivalent ((k : ℕ) + 1) (z * b).1 u.1 by rwa [hu])
    refine rationalClass_mem_of_rel_mul k hz hu1 hy (CongruenceFiltration.Aux.unitsMk_eq_iff.1 ?_)
      (hV u O D hO hu.symm hOD hu1) hyV
    have e := CongruenceFiltration.Aux.unitsMk_eq_iff.2 hzu
    rw [map_mul, hb] at e
    rw [map_mul, ← e, inv_mul_cancel_right]
  suffices key : ∀ a b : CobordismClass g g, YkEquivalent k a b → ∀ y z : Cylinder g,
      y.1 = a → z.1 = b → ∀ (hy : T.rel k y 1) (hz : T.rel k z 1),
        rationalPieceClass T k y hy ∈ V ↔ rationalPieceClass T k z hz ∈ V by
    refine (key x.1 _ ((hT.2 k _ _).1 hx) x 1 rfl rfl hx ((T.rel k).refl 1)).2 ?_
    rw [rationalClass_eq_zero T k _ ((T.rel _).refl 1)]
    exact zero_mem V
  intro a b hab
  induction hab with
  | rel a b hab =>
    obtain ⟨M, N, rfl, rfl, hMN⟩ := hab
    intro y z hy hz hy1 hz1
    refine ⟨hstep y z hy.symm hz.symm hMN hy1 hz1, fun hzV => ?_⟩
    suffices hback : ∀ c, Relation.ReflTransGen _ (Quot.mk _ N) c →
        ∀ (y : Cylinder g), y.1 = c → ∀ hy, rationalPieceClass T k y hy ∈ V from
      hback _ (hsymm k hMN) y hy hy1
    intro c hc
    induction hc with
    | refl =>
      intro y hy hy1
      obtain rfl : y = z := Subtype.ext (hy.trans hz.symm)
      exact hzV
    | tail hpre hs ih =>
      intro y hy hy1
      obtain ⟨A, B, hA, hB, hAB⟩ := hs
      have hzc := Relation.EqvGen.reflTransGen_le_eqvGen _ _ _ hpre
      obtain ⟨y', hy'⟩ := hcyl z (hz ▸ hzc)
      have hy'1 : T.rel k y' 1 := (T.rel k).trans ((T.rel k).symm ((hT.2 k z y').2
        (show YkEquivalent k z.1 y'.1 by rw [hz, hy']; exact hzc))) hz1
      exact hstep y' y (hA.trans hy'.symm) (hB.trans hy.symm) hAB hy'1 hy1 (ih y' hy' hy'1)
  | refl a =>
    intro y z hy hz hy1 hz1
    obtain rfl : y = z := Subtype.ext (hy.trans hz.symm)
    rfl
  | symm a b _ ih => exact fun y z hy hz hy1 hz1 => (ih z y hz hy hz1 hy1).symm
  | trans a b c hab _ ih ih' =>
    intro y z hy hz hy1 hz1
    obtain ⟨y', hy'⟩ := hcyl y (hy ▸ hab)
    have hy'1 : T.rel k y' 1 := (T.rel k).trans ((T.rel k).symm ((hT.2 k y y').2
      (show YkEquivalent k y.1 y'.1 by rw [hy, hy']; exact hab))) hy1
    exact (ih y y' hy hy' hy1 hy'1).trans (ih' y' z hy' hz hy'1 hz1)

/-- **The classes of a degree are in the span of values of cuts**, when single surgeries are caps
of braids with classes of trees, frames may be made of their leaves by cabling and deleting, and
the linear maps of the forms respect restriction and doubling of strands on trees. -/
theorem rationalClass_mem_span_cutValue (hT : IsYFiltration T) (k : ℕ+)
    (hsymm : ∀ (l : ℕ+) {M N : Cobordism g g}, M.IsYkSurgery l N →
      Relation.ReflTransGen (fun a b : CobordismClass g g => ∃ A B : Cobordism g g,
        Quot.mk _ A = a ∧ Quot.mk _ B = b ∧ A.IsYkSurgery l B) (Quot.mk _ N) (Quot.mk _ M))
    (htransfer : ∀ (l m : ℕ+) {M N M' L : Cobordism g g},
      Quot.mk Cobordism.Equivalent M = Quot.mk _ M' → M.IsYkSurgery l N → M'.IsYkSurgery m L →
      ∃ L₁ N₁ : Cobordism g g, Quot.mk Cobordism.Equivalent L₁ = Quot.mk _ L ∧
        L₁.IsYkSurgery l N₁ ∧ YkEquivalent m (Quot.mk _ N) (Quot.mk _ N₁))
    (hleg : ∀ {M D : Cobordism g g}, Quot.mk _ M = (1 : Cylinder g).1 →
      M.IsYkSurgery k D → ∃ (m : ℕ) (R : LagrangianClass g (g + m))
        (X X₁ : LagrangianClass m 0) (c : ↥(PureBraidGroup m)),
        (c ∈ pureLCS m k ∧
          infinitesimalClass ℚ k c ∈ Submodule.span ℚ (treeElements ℚ m k)) ∧
        IsSlotCap ↑c X ∧ IsSlotCap 1 X₁ ∧ withCap R X₁ = idClass g ∧
        YkEquivalent ((k : ℕ) + 1) (Quot.mk _ D) (withCap R X).1)
    (hdig : ∀ {m : ℕ} {R : LagrangianClass g (g + m)} {X₁ : LagrangianClass m 0},
      IsSlotCap 1 X₁ → withCap R X₁ = idClass g →
      ∃ S : FramedTangleB (g + (g + m)) 0, IsPresentedClass S R.1)
    (hdecomp : ∀ {m : ℕ} {R : LagrangianClass g (g + m)} {X₁ : LagrangianClass m 0}
      (S : FramedTangleB (g + (g + m)) 0), IsPresentedClass S R.1 → IsSlotCap 1 X₁ →
      withCap R X₁ = idClass g →
      ∃ (n : ℕ) (col : Fin n → LeafSite g n) (π : Fin n → Fin m)
        (ψ : ↥(PureBraidGroup m) →* ↥(PureBraidGroup n)),
        IsFramePlaces col ∧
        (∀ s t : Fin m, s < t → infinitesimalClass ℚ 0 (ψ (pureA s t)) =
          ∑ a ∈ strandsOver π s, ∑ b ∈ strandsOver π t, genFamily ℚ a b) ∧
        ∀ (c : ↥(PureBraidGroup m)) (X : LagrangianClass m 0)
          (Rf : LagrangianClass g (g + n)) (X' : LagrangianClass n 0),
          c ∈ pureLCS m k → IsSlotCap ↑c X → IsFrame col Rf → IsSlotCap ↑(ψ c) X' →
          YkEquivalent ((k : ℕ) + 1) (withCap R X).1 (withCap Rf X').1)
    (hframes : ∀ {m : ℕ} (col : Fin m → LeafSite g m), IsFramePlaces col →
      ∃ R : LagrangianClass g (g + m), IsFrame col R)
    (hcaps : ∀ {m : ℕ} (c : ↥(PureBraidGroup m)), c ∈ pureLCS m 1 →
      ∃ X : LagrangianClass m 0, IsSlotCap ↑c X)
    (φ : ∀ {n : ℕ}, (Fin n → LeafSite g n) → DrinfeldKohnoLieAlgebra ℚ n →ₗ[ℚ]
        RationalAssociatedGraded T)
    (hφ : ∀ {n} (col : Fin n → LeafSite g n), IsFramePlaces col → ∀ c ∈ pureLCS n k,
      ∀ (u : Cylinder g) (hu : T.rel k u 1), IsFrameForm col ↑c u →
        φ col (infinitesimalClass ℚ k c) = rationalPieceClass T k u hu)
    (hrestrict : RestrictsTrees φ k) (hdouble : DoublesTrees φ k)
    (x : Cylinder g) (hx : T.rel k x 1) :
    rationalPieceClass T k x hx ∈ Submodule.span ℚ {y | ∃ (m : ℕ) (G : Diagram (Fin k) (Fin m))
      (col : Fin m → Fin g ⊕ Fin g), G.Connected ∧ DiagramSpace.IsSubstantial Set.univ G col ∧
      IsCutValue (φ (n := (k : ℕ) + 2)) LeafSite.colour (fun a => .pair a true) G col y} := by
  refine rationalClass_mem_of_surgeries hT k hsymm htransfer _ (fun u M D hM hD h hu => ?_) x hx
  obtain ⟨m, R, X, X₁, c, ⟨hc, hclass⟩, hX, hX₁, hR, hDR⟩ := hleg hM h
  obtain ⟨S, hS⟩ := hdig hX₁ hR
  obtain ⟨n, col, π, ψ, hcol, hπ, hψ⟩ := hdecomp S hS hX₁ hR
  obtain ⟨Rf, hRf⟩ := hframes col hcol
  obtain ⟨X', hX'⟩ := hcaps (ψ c) (Subgroup.map_mem_lowerCentralSeries ψ le_top
    (Subgroup.lowerCentralSeries_antitone _ k.pos hc))
  rw [hD] at hDR
  replace hDR : YkEquivalent ((k : ℕ) + 1) u.1 (withCap Rf X').1 :=
    Relation.EqvGen.trans _ _ _ hDR (hψ c X Rf X' hc hX hRf hX')
  obtain ⟨O, hO, hOc⟩ := u.2
  obtain ⟨N, hN⟩ := Quot.exists_rep (withCap Rf X').1
  rw [← hN, ← hO] at hDR
  let v : Cylinder g := .mk N (hDR.isHomologyCylinder hOc)
  have huv : T.rel ((k : ℕ) + 1) u v := (hT.2 ⟨(k : ℕ) + 1, Nat.succ_pos _⟩ _ _).2
    (show YkEquivalent ((k : ℕ) + 1) u.1 v.1 by rw [← hO]; exact hDR)
  have hv : T.rel k v 1 :=
    (T.rel k).trans ((T.rel k).symm (T.rel_antitone (Nat.le_succ _) huv)) hu
  rw [rationalClass_eq_of_rel T k hu hv huv, ← hφ col hcol (ψ c)
    (Subgroup.map_mem_lowerCentralSeries ψ le_top hc) v hv ⟨Rf, X', hRf, hX', hN⟩]
  obtain ⟨cab, hcab⟩ := exists_cable (R := ℚ) π
  rw [DeepBraid.infinitesimalClass_map ψ cab (fun s t hst => by
    rw [infinitesimalClass_pureA hst.ne, hπ s t hst, ← genFamily_of_ne ℚ hst.ne,
      hcab s t hst.ne]) k c hc]
  refine (Submodule.span_le (p := (Submodule.span ℚ _).comap
    ((φ col).comp cab.toLinearMap))).mpr ?_ hclass
  intro y hy
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.comp_apply, LieHom.coe_toLinearMap]
  exact cable_tree_mem_span_cutValue k.pos φ hrestrict
    (fun col hcol D hc hD i => hdouble.exists_smul_positive hc hD hrestrict k.pos i hcol)
    (fun col hcol D hc hD i t hi => hdouble.apply_free hc hD hrestrict hcol hi i) hy hcab col hcol

end FiniteTypeFoundations.CylinderLie
