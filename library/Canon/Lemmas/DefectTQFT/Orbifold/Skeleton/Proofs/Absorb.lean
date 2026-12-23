/-
Ribbonisations of the foam dual to a triangulation without the networks on the discs.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Proofs.Additivity
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.FoamValue

/-!
# Ribbonisations without networks

In a ribbonisation of the foam dual to a triangulation the network on each disc ends on one line
there.  In a Reshetikhin–Turaev theory it has the value of the point on the disc, which acts on the
line, and this endomorphism moves to a coupon at an end of the line.  So the ribbonisation has the
map of a graph along the dual of the triangulation.

## Main definitions

* `DefectTQFT.Skeleton.absorb a A φ`: the morphisms `a` at the tetrahedra, composed with the
  endomorphisms `φ` of the lines.
* `DefectTQFT.Skeleton.pointsOnLine m γ f F`: the action of the points on the line `F`.

## Main results

* `DefectTQFT.Skeleton.map_eq_absorb`: endomorphisms on the lines move to the tetrahedra.
* `DefectTQFT.Skeleton.exists_graph_of_isRibbonisation`: a ribbonisation without networks.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set DGGPR DefectTQFT.RT
  DefectTQFT.SpecialOrbifoldDatum FurtherNotions.DualGraph FieldTheoryResults.Orbifold
open FurtherTheory.Orbifold (ShowsIn exists_showsIn map_eq_of_showsIn)
open FurtherTheorems.GeneralisedOrbifolds (Coupons baseColour_eq arrow_snd_map_pair)

noncomputable section

universe v u

namespace DefectTQFT.Skeleton

section Absorb

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y}
  {t : BordismTriangulation W τ τ'} {M : t.toTriangulation.Simplex 2 → C}

open Classical in
/-- The morphisms `a` at the tetrahedra, composed with the endomorphism `φ F` of the colour of every
triangle `F` at the tetrahedron `A F`. -/
def absorb (a : Coupons t M) (A : t.toTriangulation.Simplex 2 → t.toTriangulation.Simplex 3)
    (φ : ∀ F, M F ⟶ M F) : Coupons t M := fun s =>
  let φ' F := if A F = orbifoldTet t s then φ F else 𝟙 (M F)
  (φ' _ ⊗ₘ φ' _) ≫ a s ≫ (φ' _ ⊗ₘ φ' _)

variable (a : Coupons t M) {A : t.toTriangulation.Simplex 2 → t.toTriangulation.Simplex 3}
  (φ : ∀ F, M F ⟶ M F) {F : t.toTriangulation.Simplex 2} {s : Fin (orbifoldSystem t).card}

open Classical in
/-- Endomorphisms do not change the morphisms at other tetrahedra. -/
theorem absorb_update_of_ne (h : A F ≠ orbifoldTet t s) (x : M F ⟶ M F) :
    absorb a A (Function.update φ F x) s = absorb a A φ s := by
  have key : ∀ G, (if A G = orbifoldTet t s then Function.update φ F x G else 𝟙 (M G)) =
      if A G = orbifoldTet t s then φ G else 𝟙 (M G) := fun G => by
    split_ifs with hG
    · exact Function.update_of_ne (by rintro rfl; exact h hG) _ _
    · rfl
  simp only [absorb, key]

open Classical in
/-- The morphisms at the tetrahedra are additive in each endomorphism. -/
theorem absorb_update_add [Preadditive C] [MonoidalPreadditive C] (hA : F.1 ⊆ (A F).1)
    (h : A F = orbifoldTet t s) (u v : M F ⟶ M F) :
    absorb a A (Function.update φ F (u + v)) s =
      absorb a A (Function.update φ F u) s + absorb a A (Function.update φ F v) s := by
  obtain ⟨i, rfl⟩ := TriangulationB.Simplex.exists_face_eq (h ▸ hA)
  obtain ⟨j, hj⟩ := (orbifoldSystem t).exists_port (s, i.rev)
  generalize (orbifoldSystem t).outgoing (s, i.rev) = top at hj
  obtain rfl : ((orbifoldSystem t).port s top j).rev = i := by rw [hj, Fin.rev_rev]
  have key : ∀ top' j', (top', j') ≠ (top, j) →
      (orbifoldTet t s).face ((orbifoldSystem t).port s top' j').rev ≠
        (orbifoldTet t s).face ((orbifoldSystem t).port s top j).rev := fun top' j' hne e =>
    hne (Prod.ext_iff.2 ((orbifoldSystem t).port_injective
      (Fin.rev_injective ((orbifoldTet t s).face_injective e))))
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  all_goals cases top
  · simp only [absorb, h, if_true, Function.update_self,
      Function.update_of_ne (key false 1 (by simp)), Function.update_of_ne (key true 0 (by simp)),
      Function.update_of_ne (key true 1 (by simp)), MonoidalPreadditive.add_tensor,
      Preadditive.add_comp]
  · simp only [absorb, h, if_true, Function.update_self,
      Function.update_of_ne (key false 0 (by simp)), Function.update_of_ne (key false 1 (by simp)),
      Function.update_of_ne (key true 1 (by simp)), MonoidalPreadditive.add_tensor,
      Preadditive.comp_add]
  · simp only [absorb, h, if_true, Function.update_self,
      Function.update_of_ne (key false 0 (by simp)), Function.update_of_ne (key true 0 (by simp)),
      Function.update_of_ne (key true 1 (by simp)), MonoidalPreadditive.tensor_add,
      Preadditive.add_comp]
  · simp only [absorb, h, if_true, Function.update_self,
      Function.update_of_ne (key false 0 (by simp)), Function.update_of_ne (key false 1 (by simp)),
      Function.update_of_ne (key true 0 (by simp)), MonoidalPreadditive.tensor_add,
      Preadditive.comp_add]

end Absorb

section Graphs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R R' : DecoratedSurface C} {W : BordismB R.surface R'.surface}
  {G Γ : CobordismGraph (S := R) (S' := R') W}
  {β : Fin G.diagram.graph.ribbons → ℝ × ℝ × ℝ → W.carrier}
  {τ : OrderedTriangulation R.surface} {τ' : OrderedTriangulation R'.surface}
  {t : BordismTriangulation W τ τ'} {M : t.toTriangulation.Simplex 2 → C}
  {line : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {point : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}
  (hl : ∀ c top, (G.diagram.graph.legs c top).map (fun b => line b.1) =
      (legFaces (t.sign (point c)) top).map (point c).face ∧
    ∀ b ∈ G.diagram.graph.legs c top, G.diagram.graph.upward b (!top) = true)
  (hM : ∀ ρ, G.diagram.colouring.ribbon ρ = M (line ρ))

/-- The morphism `a` at a tetrahedron as one of the coupon there. -/
def couponOf (a : Coupons t M) (p : Fin G.diagram.graph.coupons) :
    G.diagram.graph.baseColour G.diagram.colouring.ribbon p false ⟶
      G.diagram.graph.baseColour G.diagram.colouring.ribbon p true :=
  eqToHom (baseColour_eq hl ((orbifoldTet t).apply_symm_apply (point p)) false
    (K := M) fun b _ => hM b.1) ≫ a ((orbifoldTet t).symm (point p)) ≫
  eqToHom (baseColour_eq hl ((orbifoldTet t).apply_symm_apply (point p)) true
    (K := M) fun b _ => hM b.1).symm

include hl in
/-- Every line has an end at each of its tetrahedra. -/
theorem exists_leg {A : t.toTriangulation.Simplex 3} {F : t.toTriangulation.Simplex 2}
    (hA : F.1 ⊆ A.1) : ∃ e top, (line.symm F, e) ∈ G.diagram.graph.legs (point.symm A) top := by
  obtain ⟨i, hi⟩ := TriangulationB.Simplex.exists_face_eq hA
  obtain ⟨top, htop⟩ : ∃ top, i ∈ legFaces (t.sign A) top := by
    rcases Int.units_eq_one_or (t.sign A) with h | h <;> rw [h] <;> fin_cases i <;> decide
  have : F ∈ (G.diagram.graph.legs (point.symm A) top).map fun b => line b.1 := by
    rw [(hl _ top).1, Equiv.apply_symm_apply, ← hi]
    exact List.mem_map_of_mem htop
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 this
  exact ⟨b.2, top, by rwa [Equiv.symm_apply_apply]⟩

end Graphs

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} {R R' : DecoratedSurface C}
  {W : BordismB R.surface R'.surface} {τ : OrderedTriangulation R.surface}
  {τ' : OrderedTriangulation R'.surface} {t : BordismTriangulation W τ τ'}

section Move

variable {G Γ : CobordismGraph (S := R) (S' := R') W}
  {β : Fin G.diagram.graph.ribbons → ℝ × ℝ × ℝ → W.carrier} {M : t.toTriangulation.Simplex 2 → C}
  {line : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {point : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}
  (hl : ∀ c top, (G.diagram.graph.legs c top).map (fun b => line b.1) =
      (legFaces (t.sign (point c)) top).map (point c).face ∧
    ∀ b ∈ G.diagram.graph.legs c top, G.diagram.graph.upward b (!top) = true)
  (hM : ∀ ρ, G.diagram.colouring.ribbon ρ = M (line ρ)) (hθ : TensorCat.IsModular k θ)
  (hd : d ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ d) (hβ : HasCubes G β)
  {a : Coupons t M} (ha : ∀ p, Arrow.mk (G.diagram.colouring.coupon p) =
    Arrow.mk (a ((orbifoldTet t).symm (point p))))
  {A : t.toTriangulation.Simplex 2 → t.toTriangulation.Simplex 3} (hA : ∀ F, F.1 ⊆ (A F).1)
  {E : ∀ F, RibbonDiagramB C (FreeMonoidalCategory.of (M F, true))
    (FreeMonoidalCategory.of (M F, true))}

include hθ hd hβ ha hA

/-- Automorphisms on the lines move to the tetrahedra. -/
theorem map_eq_absorb_of_iso (φ : ∀ F, M F ≅ M F)
    (hE : ∀ F, RibbonDiagramB.eval θ (E F) = (φ F).hom)
    (hΓ : ShowsIn G β (a := fun r => (M (line r), true)) (fun r => E (line r)) Γ) (n : ℤ) :
    Z.map (⟨W, Γ, n⟩ : DecoratedCobordism R R') =
      Z.map (⟨W, withMorphisms G (couponOf hl hM (absorb a A fun F => (φ F).hom)), n⟩ :
        DecoratedCobordism R R') := by
  classical
  choose e top hleg using fun F => exists_leg hl (hA F)
  let φ' (s : t.toTriangulation.Simplex 3) (F : t.toTriangulation.Simplex 2) :
    M F ≅ M F := if A F = s then φ F else Iso.refl _
  have hs := fun p => (orbifoldTet t).apply_symm_apply (point p)
  refine map_eq_recolour hθ hd Z (G := G) (H := Γ) (β := β)
    (fun r => ?_) (fun r p top top' h => Bool.false_ne_true (eq_of_mem_legs hl h.2 h.1))
    hβ (X := fun r => M (line r)) (funext hM) (fun r => φ (line r)) (fun r => e (line r))
    (fun r h => h.2 _ _ (by simpa using hleg (line r))) _ (fun p u hu => ?_)
    (E := fun r => E (line r)) (fun r => hE _) hΓ n
  · have h := hleg (line r)
    rw [Equiv.symm_apply_apply] at h
    exact G.diagram.annular_eq_false_of_mem_legs h
  · have key : ∀ tp, _ := fun tp => baseColour_eq hl (hs p) tp
      (K := fun F => (⟨M F, M F, if tp then φ' (point p) F
        else (φ' (point p) F).symm⟩ : IsoGraph (𝟭 C))) fun b hb =>
          (absorbed_eq hl (fun r => φ (line r)) hleg hb).trans (by
            dsimp only [φ']
            cases tp <;> split_ifs <;> rfl)
    refine (arrow_snd_map_pair (key false) (key true) u (hu.trans (ha p))).trans
      (Eq.trans (congrArg Arrow.mk ?_) (Assembly.arrow_mk_eqToHom _ _ _).symm)
    have h : ∀ F, (φ' (point p) F).hom =
        if A F = orbifoldTet t ((orbifoldTet t).symm (point p)) then (φ F).hom else 𝟙 (M F) :=
      fun F => by
        rw [hs p]
        dsimp only [φ']
        split_ifs <;> rfl
    simp only [if_true, h, absorb]

/-- **Endomorphisms on the lines move to the tetrahedra**: a graph with expressions on its lines,
whose values are the endomorphisms `φ`, has the map of the graph in which they are composed with the
coupons at the tetrahedra `A`. -/
theorem map_eq_absorb (φ : ∀ F, M F ⟶ M F) (hE : ∀ F, RibbonDiagramB.eval θ (E F) = φ F)
    (hΓ : ShowsIn G β (a := fun r => (M (line r), true)) (fun r => E (line r)) Γ) (n : ℤ) :
    Z.map (⟨W, Γ, n⟩ : DecoratedCobordism R R') =
      Z.map (⟨W, withMorphisms G (couponOf hl hM (absorb a A φ)), n⟩ :
        DecoratedCobordism R R') := by
  classical
  have hfus := hθ.1.1
  have hfin : ∀ X Y : C, FiniteDimensional k (X ⟶ Y) :=
    TensorCat.IsLocallyFinite.finite_hom (k := k)
  have hpart : ∀ r, ManifoldFigure.part G.figure (β r '' Icc 0 1) = Figure.image (𝓡∂ (2 + 1)) (β r)
      (RibbonDiagramB.id (FreeMonoidalCategory.of (M (line r), true))).figure := fun r => by
    rw [← hM]
    exact hβ.part_eq r
  choose K hK using fun f : ∀ r, M (line r) ⟶ M (line r) => exists_showsIn G hβ.isOrientedCube
    hβ.disjoint hpart fun r => RibbonDiagramB.coupon _ _ (f r)
  refine (map_eq_of_showsIn Z hθ hd hβ.isOrientedCube hβ.disjoint hpart
    (E' := fun r => RibbonDiagramB.coupon _ _ (φ (line r))) (fun r => hE _) hΓ (hK _).1 n).trans ?_
  refine eq_of_forall_add (E := fun F => M F ⟶ M F) (U := fun F => {x | IsIso x}) (fun F x => ?_)
    (f := fun φ => Z.map (⟨W, K fun r => φ (line r), n⟩ : DecoratedCobordism R R'))
    (g := fun φ => Z.map (⟨W, withMorphisms G (couponOf hl hM (absorb a A φ)), n⟩ :
      DecoratedCobordism R R')) (fun φ F u v => ?_) (fun φ F u v => ?_) (fun φ hφ => ?_) φ
  · have : FiniteDimensional k (End (M F)) := hfin (M F) (M F)
    obtain ⟨u, v, hu, hv, h⟩ := exists_isUnit_add k (A := End (M F)) x
    exact ⟨u, (isUnit_iff_isIso _).1 hu, v, (isUnit_iff_isIso _).1 hv, h⟩
  · obtain ⟨r, rfl⟩ := line.surjective F
    have key : ∀ x : M (line r) ⟶ M (line r), (fun r' => Function.update φ (line r) x (line r')) =
        Function.update (fun r' => φ (line r')) r x := fun x => funext fun r' => by
      by_cases h : r' = r
      · subst h
        simp
      · rw [Function.update_of_ne h, Function.update_of_ne (line.injective.ne h)]
    simp only [key]
    exact map_showsIn_add Z hβ (funext hM) (fun f => (hK f).1) _ r u v n
  · have key : ∀ x, couponOf hl hM (absorb a A (Function.update φ F x)) =
        Function.update (couponOf hl hM (absorb a A φ)) (point.symm (A F))
          (couponOf hl hM (absorb a A (Function.update φ F x)) (point.symm (A F))) :=
      fun x => funext fun p => by
        by_cases h : p = point.symm (A F)
        · subst h
          rw [Function.update_self]
        · rw [Function.update_of_ne h, couponOf, absorb_update_of_ne a φ (fun h' => h ?_), couponOf]
          rw [Equiv.apply_symm_apply] at h'
          rw [h', Equiv.symm_apply_apply]
    have hadd : couponOf hl hM (absorb a A (Function.update φ F (u + v))) (point.symm (A F)) =
        couponOf hl hM (absorb a A (Function.update φ F u)) (point.symm (A F)) +
          couponOf hl hM (absorb a A (Function.update φ F v)) (point.symm (A F)) := by
      simp only [couponOf]
      rw [absorb_update_add a φ (hA F) (by simp), Preadditive.add_comp, Preadditive.comp_add]
    rw [key (u + v), key u, key v, hadd]
    exact map_withMorphisms_add Z _ _ _ _ n
  · exact map_eq_absorb_of_iso hl hM hθ hd Z hβ ha hA
      (fun F => @asIso _ _ _ _ (φ F) (hφ F)) (E := fun F => RibbonDiagramB.coupon _ _ (φ F))
      (fun F => rfl) (hK _).1 n

end Move

variable {D : SpecialOrbifoldDatum k θ}

/-- The endomorphism by which the points `γ` act on the line dual to the triangle `F`, those of the
discs whose networks end there. -/
def pointsOnLine (m : t.toTriangulation.Simplex 2 → D.LineLabel)
    (γ : t.toTriangulation.Simplex 1 → (D.A ⟶ D.A))
    (f : t.toTriangulation.Simplex 1 → t.toTriangulation.Simplex 2)
    (F : t.toTriangulation.Simplex 2) : (m F).1 ⟶ (m F).1 :=
  let point (i : Fin 3) := if f (F.face i) = F then D.actOnLine (m F) i (γ (F.face i)) else 𝟙 _
  point 0 ≫ point 1 ≫ point 2

/-- **A ribbonisation without networks**: it has the map of a graph along the dual of the
triangulation.  The points of the discs act at any tetrahedra `A` at the lines where the networks
end. -/
theorem exists_graph_of_isRibbonisation (hθ : TensorCat.IsModular k θ)
    (hd : d ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ d)
    {m : t.toTriangulation.Simplex 2 → D.LineLabel}
    {γ : t.toTriangulation.Simplex 1 → (D.A ⟶ D.A)} (hγ : ∀ e, IsCentralEnd (γ e))
    {a : t.toTriangulation.Simplex 3 → Arrow C} {Γ : CobordismGraph (S := R) (S' := R') W}
    (hΓ : D.IsRibbonisation t m γ a Γ) :
    ∃ (f : t.toTriangulation.Simplex 1 → t.toTriangulation.Simplex 2)
      (a₀ : Coupons t fun F => (m F).1), (∀ e, e.1 ⊆ (f e).1) ∧
      (∀ s, Arrow.mk (a₀ s) = a (orbifoldTet t s)) ∧
      ∀ (A : t.toTriangulation.Simplex 2 → t.toTriangulation.Simplex 3) (n : ℤ),
        (∀ F, F.1 ⊆ (A F).1) →
        ∃ (G : CobordismGraph (S := R) (S' := R') W)
          (line : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2)
          (point : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3),
          IsAlongDual t G line point ∧
          (∀ ρ, G.diagram.colouring.ribbon ρ = (m (line ρ)).1) ∧
          (∀ p s, point p = orbifoldTet t s → Arrow.mk (G.diagram.colouring.coupon p) =
            Arrow.mk (absorb a₀ A (pointsOnLine m γ f) s)) ∧
          Z.map (⟨W, Γ, n⟩ : DecoratedCobordism R R') =
            Z.map (⟨W, G, n⟩ : DecoratedCobordism R R') := by
  obtain ⟨G, line, point, f, N, β, hG, hM, ha, hf, hβ, hdis, hout⟩ := hΓ
  have hl : ∀ c top, (G.diagram.graph.legs c top).map (fun b => line b.1) =
        (legFaces (t.sign (point c)) top).map (point c).face ∧
      ∀ b ∈ G.diagram.graph.legs c top, G.diagram.graph.upward b (!top) = true := by
    obtain ⟨φ, r, -, -, -, hl, -⟩ := hG
    exact fun c top => ⟨(hl c top).1.trans (List.filter_eq_self.2 fun _ _ => by simp), (hl c top).2⟩
  choose E hE hv using fun F => D.exists_lineWithNetworks_eq t f hγ (fun e => (hf e).2) (m F) F
  have hs := fun s => (point.apply_symm_apply (orbifoldTet t s)).symm
  let a₀ : Coupons t fun F => (m F).1 := fun s =>
    eqToHom (baseColour_eq hl (hs s) false (K := fun F => (m F).1) fun b _ => hM b.1).symm ≫
      G.diagram.colouring.coupon (point.symm (orbifoldTet t s)) ≫
      eqToHom (baseColour_eq hl (hs s) true (K := fun F => (m F).1) fun b _ => hM b.1)
  have ha₀ : ∀ s, Arrow.mk (a₀ s) = a (orbifoldTet t s) := fun s =>
    (Assembly.arrow_mk_eqToHom _ _ _).trans ((ha _).trans (congrArg a (hs s).symm))
  refine ⟨f, a₀, fun e => (hf e).1, ha₀, fun A n hA =>
    ⟨withMorphisms G (couponOf hl hM (absorb a₀ A (pointsOnLine m γ f))), line, point, hG, hM,
      fun p s hp => ?_, ?_⟩⟩
  · obtain rfl : (orbifoldTet t).symm (point p) = s := (orbifoldTet t).symm_apply_eq.2 hp
    exact Assembly.arrow_mk_eqToHom _ _ _
  · refine map_eq_absorb hl hM hθ hd Z (β := fun r => β (line r))
      ⟨fun r => (hβ _).1, fun r r' h => hdis (line.injective.ne h), fun r => ?_, fun r => ?_⟩
      (fun p => (ha p).trans ((ha₀ _).trans (by simp)).symm) hA (E := E) _ hv
      ⟨fun r => (hβ (line r)).2.2.2.trans
        (congrArg (Figure.image _ _) (congrArg RibbonDiagramB.figure (hE (line r)))), ?_⟩ n
    · have h := (hβ (line r)).2.1
      rwa [Equiv.symm_apply_apply] at h
    · rw [hM]
      exact (hβ _).2.2.1
    · rw [show (⋃ r, β (line r) '' Icc 0 1) = ⋃ F, β F '' Icc 0 1 from
        line.surjective.iUnion_comp fun F => β F '' Icc 0 1]
      exact hout

end DefectTQFT.Skeleton

end
