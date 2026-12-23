/-
Extension of families of cocones from colimit cocones.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Criterion.Colimit

/-!
# Families of cocones that start at a colimit cocone

A family of cocones indexed by the boundary of `Δ[n + 1]` whose cocone at the vertex `0` is that
of a colimit cocone extends to a family indexed by `Δ[n + 1]`:
`FactorizationHomology.Bridge.exists_extension_of_isColimitCocone`.

* `exists_cylinder_family`: such a family gives data on the cylinder over the boundary;
* `exists_family_of_cylinder`: data on the cylinder over the simplex give a family back;
* `CoconeFamily.family_transf`: a family is that of the data between its pullbacks.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam CellMap

variable {k : Type w} [CommRing k] {K W W' : SSet.{w + 2}}

namespace CoconeFamily

variable {P : CellMap k K} {V : CellMap k W} (D : CoconeFamily P V)

theorem natPair_aux {X Y Z : PrOp.Fam.{w} k} {u : Z ⟶ Z} (hu : u = 𝟙 Z) {i : X ⟶ Y}
    {L : X ⟶ Z} {L' : Y ⟶ Z} {n : L' ≫ u ⟶ L'} {e : L' ≫ u = L'} (hn : n = eqToHom e)
    (c : L ⟶ i ≫ L') :
    PrOp.Fam.whiskerRight c u ≫ PrOp.Fam.whiskerLeft i n ≍ c := by
  subst hu hn
  rw [whiskerLeft_eqToHom]
  refine (comp_eqToHom_heq _ _).trans ?_
  refine cell_heq_of_app (Category.comp_id _) (Category.comp_id _) fun x => ?_
  rw [cellApp_whiskerRight]
  rfl

/-- The isomorphism of an edge and a vertex. -/
theorem natPair_id_heq {a b : K _⦋0⦌} (e : SSet.Edge a b) (v : W _⦋0⦌) :
    D.natPair e (SSet.Edge.id v) ≍ (D.cone v).cell e :=
  natPair_aux (V.map_id v) (D.nu_id v b) _

theorem natPair_left_aux {X Z E : PrOp.Fam.{w} k} {i : X ⟶ X} (hi : i = 𝟙 X) {L : X ⟶ Z}
    {M : Z ⟶ E} {L' : X ⟶ E} {c : L ⟶ i ≫ L} {e : L = i ≫ L} (hc : c = eqToHom e)
    (n : L ≫ M ⟶ L') : PrOp.Fam.whiskerRight c M ≫ PrOp.Fam.whiskerLeft i n ≍ n := by
  subst hi hc
  rw [whiskerRight_eqToHom]
  refine (eqToHom_comp_heq _ _).trans ?_
  refine cell_heq_of_app (Category.id_comp _) (Category.id_comp _) fun x => ?_
  rw [cellApp_whiskerLeft]
  rfl

theorem natPair_id_left_heq (a : K _⦋0⦌) {v v' : W _⦋0⦌} (f : SSet.Edge v v') :
    D.natPair (SSet.Edge.id a) f ≍ D.nu f a :=
  natPair_left_aux (P.map_id a) (e := show (D.cone v).leg a =
      P.map (SSet.Edge.id a) ≫ (D.cone v).leg a by rw [P.map_id, Category.id_comp])
    (cell_ext fun x => ((congrArg (cellApp · x) ((D.cone v).toTransf.nat_id a)).trans
      (cellApp_eqToHom _ x)).trans (cellApp_eqToHom _ x).symm) _

theorem edgeCocone_eq {E : PrOp.Fam.{w} k} {G G' : EdgeCocone P E} (hl : G.leg = G'.leg)
    (hc : ∀ {a b : K _⦋0⦌} (e : SSet.Edge a b), G.cell e ≍ G'.cell e) : G = G' := by
  obtain ⟨leg, _, cell, _⟩ := G
  obtain ⟨leg', _, cell', _⟩ := G'
  subst hl
  obtain rfl : @cell = @cell' := by
    funext a b e
    exact eq_of_heq (hc e)
  rfl

/-- A family is that of the data between its pullbacks. -/
theorem family_transf (h : ∀ w, IsUnaryHom (D.transf.app w)) : D.transf.family h = D :=
  eq_of_heq (heq_of_nu rfl
    (fun v => heq_of_eq (edgeCocone_eq rfl fun e =>
      (eqToHom_comp_heq _ _).trans (D.natPair_id_heq e v)))
    fun f a => (comp_eqToHom_heq _ _).trans (D.natPair_id_left_heq a f))

/-- A family is determined by the data between its pullbacks. -/
theorem heq_of_transf {V' : CellMap k W} (hV : V' = V) {D' : CoconeFamily P V'}
    (h : D'.transf ≍ D.transf) : D' ≍ D := by
  subst hV
  refine heq_of_eq ?_
  rw [← D.family_transf fun w => (D.cone w.2).isUnary_leg w.1,
    ← D'.family_transf fun w => (D'.cone w.2).isUnary_leg w.1]
  have e := eq_of_heq h
  simp only [e]

end CoconeFamily

theorem Transf.comap_heq {X Y : SSet.{w + 2}} {D D' : Fin 2 → CellMap k X} (h : D' = D)
    {τ : Transf D} {τ' : Transf D'} (hτ : τ ≍ τ') (f : Y ⟶ X) : τ.comap f ≍ τ'.comap f := by
  subst h
  rw [eq_of_heq hτ]

/-! ### Cylinders -/

theorem comap_transf_heq (G : CellMap k ((K ⊗ W) ⊗ Δ[1])) (f : W' ⟶ W) :
    (G.comap ((K ◁ f) ▷ Δ[1])).transf ≍ G.transf.comap (K ◁ f) :=
  G.transf_comap _

/-- A family that starts at the cocone of data on a cylinder gives data on a cylinder. -/
theorem exists_cylinder_family {H : CellMap k (K ⊗ Δ[1])} (hu : H.IsUnary) {E : PrOp.Fam.{w} k}
    (h₁ : H.comap (endAt K 1) = constData K E) {V : CellMap k W} (hV : V.IsUnary)
    (D : CoconeFamily (H.comap (endAt K 0)) V) (v₀ : W _⦋0⦌) (hv : V.obj v₀ = E)
    (hl : ∀ a, (D.cone v₀).leg a ≍ (H.cocone hu h₁).leg a)
    (hc : ∀ {a b : K _⦋0⦌} (e : SSet.Edge a b),
      (D.cone v₀).cell e ≍ (H.cocone hu h₁).cell e) :
    ∃ G : CellMap k ((K ⊗ W) ⊗ Δ[1]), G.IsUnary ∧ G.comap (atVertex v₀ ▷ Δ[1]) = H ∧
      G.comap (endAt _ 0) = (H.comap (endAt K 0)).comap (fst K W) ∧
      G.comap (endAt _ 1) = V.comap (snd K W) ∧ G.transf ≍ D.transf := by
  have hV₀ : V.comap (SSet.const v₀) = constData K E :=
    (comap_const V _).trans (congrArg (constData K) hv)
  have hends : ∀ ε, (![(H.comap (endAt K 0)).comap (fst K W), V.comap (snd K W)] ε).comap
      (atVertex v₀) = H.comap (endAt K ε) := fun ε => by
    rcases fin_two_cases ε with rfl | rfl
    · exact CellMap.ext_of_tri fun _ => rfl
    · exact ((CellMap.ext_of_tri fun _ => rfl : _ = V.comap (SSet.const v₀)).trans hV₀).trans
        h₁.symm
  obtain ⟨G, hGu, hGj, hGe, hGτ⟩ := exists_cylinder (atVertex v₀)
    (fun _ _ e => congrArg (fun q : (K ⊗ W).obj _ => q.1) e)
    (fun _ _ e => congrArg (fun q : (K ⊗ W).obj _ => q.1) e)
    H (D := ![(H.comap (endAt K 0)).comap (fst K W), V.comap (snd K W)]) (fun ε => by
      rcases fin_two_cases ε with rfl | rfl
      · exact (hu.comap _).comap _
      · exact hV.comap _)
    hends D.transf (fun z => (D.cone z.2).isUnary_leg z.1) (by
      have hpt : ∀ a : K _⦋0⦌, (atVertex v₀).app _ a = ((a, v₀) : (K ⊗ W) _⦋0⦌) := fun a =>
        Prod.ext rfl (InfinityCat.const_app_vertex v₀ a)
      refine Transf.heq_of_app (funext hends) (fun a => ?_) fun {a b} e => ?_
      · exact (congr_arg_heq D.transf.app (hpt a)).trans
          ((hl a).trans (Transf.app_cast _ _ a))
      · refine HEq.trans ?_ ((hc e).trans (Transf.nat_cast _ _ e))
        refine HEq.trans ?_ (D.natPair_id_heq e v₀)
        exact D.transf.nat_edge_heq (e := e.map (atVertex v₀))
          (e' := prodEdge e (SSet.Edge.id v₀)) (hpt a) (hpt b) (Prod.ext rfl (by
            change (SSet.const v₀ : K ⟶ W).app (op ⦋1⦌) e.edge = W.σ 0 v₀
            rw [SSet.const_app]
            exact map_op_congr v₀ (f := SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
              (g := SimplexCategory.σ (0 : Fin 1)) (Subsingleton.elim _ _))))
  exact ⟨G, hGu, hGj, hGe 0, hGe 1, hGτ⟩

/-- The data of a cylinder over restricted ends give a family that restricts to the given one. -/
theorem exists_family_of_cylinder {P : CellMap k K} {V : CellMap k W'} (D : CoconeFamily P V)
    (i : W' ⟶ W) {G : CellMap k ((K ⊗ W') ⊗ Δ[1])} (hG : G.transf ≍ D.transf)
    {G₂ : CellMap k ((K ⊗ W) ⊗ Δ[1])} (hu : G₂.IsUnary) {V₂ : CellMap k W}
    (e₀ : G₂.comap (endAt _ 0) = P.comap (fst K W))
    (e₁ : G₂.comap (endAt _ 1) = V₂.comap (snd K W)) (hi : G₂.comap ((K ◁ i) ▷ Δ[1]) = G)
    (hV : V₂.comap i = V) : ∃ D' : CoconeFamily P V₂, D'.comap i ≍ D := by
  have hends : (fun ε => G₂.comap (endAt _ ε)) = ![P.comap (fst K W), V₂.comap (snd K W)] :=
    funext fun ε => by rcases fin_two_cases ε with rfl | rfl <;> [exact e₀; exact e₁]
  have hτ := Transf.isUnary_cast hends G₂.transf (isUnary_transf hu)
  refine ⟨(G₂.transf.cast hends).family hτ, D.heq_of_transf hV ?_⟩
  refine (CoconeFamily.transf_comap _ _).symm.trans ?_
  rw [Transf.transf_family]
  refine HEq.trans ?_ hG
  refine HEq.trans ?_ (congr_arg_heq CellMap.transf hi)
  refine HEq.trans ?_ (comap_transf_heq G₂ _).symm
  exact Transf.comap_heq hends (Transf.cast_heq hends G₂.transf) _

/-! ### The lifting property -/

variable (h : K ⊗ Δ[1] ⟶ (underlying (PrOp.proj.{w} k) : SSet.{w + 2}))
  {x : (underlying (PrOp.proj.{w} k) : SSet.{w + 2}) _⦋0⦌} {E : PrOp.Fam.{w} k}
  (h₁ : (ofHom (h ≫ (underlying (PrOp.proj k)).ι)).comap (endAt K 1) = constData K E)
  (hE : (ofHom (underlying (PrOp.proj k)).ι).obj x = E)

include hE in
/-- A map out of a boundary into the slice whose first vertex is the given cocone. -/
theorem exists_map_boundary {n : ℕ} {V : CellMap k (∂Δ[n + 1] : SSet.{w + 2})} (hV : V.IsUnary)
    (hv : V.obj (boundaryVertex n 0) = E)
    {G : CellMap k ((K ⊗ (∂Δ[n + 1] : SSet.{w + 2})) ⊗ Δ[1])} (hGu : G.IsUnary)
    (hGj : G.comap (atVertex (boundaryVertex n 0) ▷ Δ[1]) =
      ofHom (h ≫ (underlying (PrOp.proj k)).ι))
    (hG₀ : G.comap (endAt _ 0) = (ofHom ((SSet.ι₀ ≫ h) ≫ (underlying (PrOp.proj k)).ι)).comap
      (fst K (∂Δ[n + 1] : SSet.{w + 2})))
    (hG₁ : G.comap (endAt _ 1) = V.comap (snd K (∂Δ[n + 1] : SSet.{w + 2})))
    (hx : SSet.ι₁ ≫ h = SSet.const x) :
    ∃ (hg₀ : SSet.ι₀ ≫ hGu.hom = fst K _ ≫ SSet.ι₀ ≫ h)
      (hg₁ : SSet.ι₁ ≫ hGu.hom = snd K _ ≫ hV.hom),
      (altSlice.lift hGu.hom hV.hom hg₀ hg₁).app _ (boundaryVertex n 0) =
        altSlice.coconeVertex h x hx := by
  have hg₀ : SSet.ι₀ ≫ hGu.hom = fst K _ ≫ SSet.ι₀ ≫ h := by
    rw [← cancel_mono (underlying (PrOp.proj k)).ι, Category.assoc, hGu.hom_ι]
    refine ((toHom_comap G (endAt _ 0)).symm.trans (congrArg toHom hG₀)).trans ?_
    rw [toHom_comap, toHom_ofHom]
    simp only [Category.assoc]
  have hg₁ : SSet.ι₁ ≫ hGu.hom = snd K _ ≫ hV.hom := by
    rw [← cancel_mono (underlying (PrOp.proj k)).ι, Category.assoc, hGu.hom_ι, Category.assoc,
      hV.hom_ι]
    exact ((toHom_comap G (endAt _ 1)).symm.trans (congrArg toHom hG₁)).trans
      (toHom_comap V _)
  have hyo : (SSet.yonedaEquiv (n := ⦋0⦌)).symm (boundaryVertex.{w + 2} n 0) =
      SSet.const (boundaryVertex n 0) := by
    refine (SSet.yonedaEquiv (n := ⦋0⦌)).injective ?_
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
  refine ⟨hg₀, hg₁, altSlice.obj_ext ?_ ?_⟩
  · change ((K ◁ (SSet.yonedaEquiv (n := ⦋0⦌)).symm (boundaryVertex n 0)) ▷ Δ[1]) ≫ hGu.hom =
      (fst K Δ[0] ▷ Δ[1]) ≫ h
    have hj : (K ◁ (SSet.yonedaEquiv (n := ⦋0⦌)).symm (boundaryVertex.{w + 2} n 0)) =
        fst K Δ[0] ≫ atVertex (boundaryVertex n 0) := by
      rw [hyo, atVertex, comp_lift, Category.comp_id, SSet.comp_const]
      exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [hj, comp_whiskerRight_assoc]
    congr 1
    rw [← cancel_mono (underlying (PrOp.proj k)).ι, Category.assoc, hGu.hom_ι, ← toHom_comap, hGj,
      toHom_ofHom]
  · change (SSet.yonedaEquiv (n := ⦋0⦌)).symm (boundaryVertex n 0) ≫ hV.hom = SSet.const x
    rw [hyo, ← cancel_mono (underlying (PrOp.proj k)).ι, Category.assoc, hV.hom_ι,
      ← toHom_comap, comap_const, hv, ← hE, ← comap_const, toHom_comap, toHom_ofHom]

include hE in
/-- A family that starts at a colimit cocone extends from the boundary of a simplex. -/
theorem exists_extension_of_isColimitCocone (hx : IsColimitCocone h x) {n : ℕ}
    {V : CellMap k (∂Δ[n + 1] : SSet.{w + 2})} (hV : V.IsUnary)
    (D : CoconeFamily ((ofHom (h ≫ (underlying (PrOp.proj k)).ι)).comap (endAt K 0)) V)
    (hv : V.obj (boundaryVertex n 0) = E)
    (hl : ∀ a, (D.cone (boundaryVertex n 0)).leg a ≍
      (((ofHom (h ≫ (underlying (PrOp.proj k)).ι))).cocone (isUnary_ofHom_ι h) h₁).leg a)
    (hc : ∀ {a b : K _⦋0⦌} (e : SSet.Edge a b), (D.cone (boundaryVertex n 0)).cell e ≍
      (((ofHom (h ≫ (underlying (PrOp.proj k)).ι))).cocone (isUnary_ofHom_ι h) h₁).cell e) :
    ∃ V' : CellMap k (Δ[n + 1] : SSet.{w + 2}), V'.IsUnary ∧ V'.comap (∂Δ[n + 1]).ι = V ∧
      ∃ D' : CoconeFamily ((ofHom (h ≫ (underlying (PrOp.proj k)).ι)).comap (endAt K 0)) V',
        D'.comap (∂Δ[n + 1]).ι ≍ D := by
  have e₀ : ofHom ((SSet.ι₀ ≫ h) ≫ (underlying (PrOp.proj k)).ι) =
      (ofHom (h ≫ (underlying (PrOp.proj k)).ι)).comap (endAt K 0) := by
    rw [← ofHom_comp, ← Category.assoc]
    rfl
  obtain ⟨hx₁, hinit⟩ := hx
  obtain ⟨G, hGu, hGj, hG₀, hG₁, hGτ⟩ :=
    exists_cylinder_family (isUnary_ofHom_ι h) h₁ hV D _ hv hl hc
  obtain ⟨hg₀, hg₁, hg⟩ := exists_map_boundary h hE hV hv hGu hGj
    (hG₀.trans (congrArg
      (fun D : CellMap k K => D.comap (fst K (∂Δ[n + 1] : SSet.{w + 2}))) e₀.symm)) hG₁ hx₁
  obtain ⟨τ, hτ⟩ := hinit n _ hg
  obtain ⟨G', v', k₀, k₁, rfl⟩ := altSlice.exists_lift_eq τ
  rw [altSlice.comp_lift] at hτ
  obtain ⟨hG', hv'⟩ := altSlice.eq_of_lift_eq hτ
  have hV₂ : (ofHom (v' ≫ (underlying (PrOp.proj k)).ι)).comap (∂Δ[n + 1]).ι = V := by
    rw [← ofHom_comp, ← Category.assoc, hv', hV.hom_ι, ofHom_toHom]
  have hG₂ : (ofHom (G' ≫ (underlying (PrOp.proj k)).ι)).comap ((K ◁ (∂Δ[n + 1]).ι) ▷ Δ[1]) =
      G := by
    rw [← ofHom_comp, ← Category.assoc, hG', hGu.hom_ι, ofHom_toHom]
  exact ⟨_, isUnary_ofHom_ι v', hV₂, exists_family_of_cylinder D _ hGτ (isUnary_ofHom_ι G')
    ((comap_endAt_ofHom k₀).trans (congrArg
      (fun D : CellMap k K => D.comap (fst K (Δ[n + 1] : SSet.{w + 2}))) e₀))
    (comap_endAt_ofHom k₁) hG₂ hV₂⟩

end FactorizationHomology.Bridge

end
