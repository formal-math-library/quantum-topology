/-
Invariance of the value under the bistellar moves with one new vertex.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.StarValue
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.ValueCongr

/-!
# Bistellar moves with a new vertex

A bistellar move that puts a new vertex, the last one, into a tetrahedron gives the subdivision of
that tetrahedron at its centre, counted in another order, so it keeps the value once the balls of
pillows and of moves exist.

## Main results

* `DefectTQFT.NamedTriangulation.IsExchangeOf.toSingular_star_new`: the new tetrahedra.
* `DefectTQFT.SurgeryHQFT.Labelling.isValueData_iff_of_reindex`,
  `DefectTQFT.SurgeryHQFT.Labelling.isGraphMap_iff_of_reindex`: labellings counted in two orders.
* `DefectTQFT.SurgeryHQFT.triangulationValue_move_new`: the invariance.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set
open StateSum (IsFlatOn)
open DefectTQFT.Away (Agree transfer)
open DefectTQFT.ModelBall (point toCentre)
open Canon.Stellar (push)
open scoped Manifold ContDiff

universe w' v

noncomputable section

namespace DefectTQFT

namespace NamedTriangulation

variable {W : Type} [TopologicalSpace W] {p q : NamedTriangulation W ℕ} {A Q : Finset ℕ}

/-- **The tetrahedra around a new vertex**, the last of the five, are those of the subdivision at
the centre. -/
theorem IsExchangeOf.toSingular_star_new (hex : p.IsExchangeOf q A Q) {v : Fin 5 ↪ ℕ}
    (hA : A = Finset.univ.map (Fin.castSuccEmb.trans v)) (hQ : Q = {v 4})
    {sp : p.T.Simplex 3} (hsp : p.name ∘ sp.vertex = v ∘ Fin.castSucc)
    {sq : Fin 4 → q.T.Simplex 3} (hsq : ∀ i, q.name ∘ (sq i).vertex = v ∘ i.castSucc.succAbove)
    (i : Fin 4) (y : stdSimplex ℝ (Fin 4)) :
    (sq i).toSingular y = sp.toSingular (toCentre (point i.castSucc y)) := by
  classical
  set x := point i.castSucc y with hx
  obtain ⟨w, hw⟩ := p.T.toHomeomorph.surjective (sp.toSingular (toCentre x))
  obtain ⟨z, hz, hzw⟩ := hex.apply_transfer w
  obtain ⟨z', hz'⟩ := q.T.toHomeomorph.surjective ((sq i).toSingular y)
  have hq : q.coord z' = extend v (x : Fin 5 → ℝ) 0 :=
    q.coord_star (missing := Fin.castSuccEmb) hsq hz'
  have hp : p.coord w = extend (v ∘ Fin.castSucc) (toCentre x : Fin 4 → ℝ) 0 :=
    hsp ▸ p.coord_of_toSingular_eq hw
  have hpv : ∀ a : Fin 4, p.coord w (v a.castSucc) = x a.castSucc + x (Fin.last 4) / 4 :=
    fun a => by
      rw [hp]
      exact ((v.injective.comp (Fin.castSucc_injective 4)).extend_apply _ _ a).trans
        (ModelBall.toCentre_apply x a)
  have hμ : A.inf' hex.exchange.nonempty_left (p.coord w) = x (Fin.last 4) / 4 := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun b hb => ?_)
    · have hi : v i.castSucc ∈ A := hA ▸ Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩
      refine (Finset.inf'_le _ hi).trans ?_
      rw [hpv, hx, ModelBall.point_apply_self, zero_add]
    · obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 (hA ▸ hb)
      show _ ≤ p.coord w (v a.castSucc)
      rw [hpv]
      exact le_add_of_nonneg_left (x.2.1 _)
  have e : transfer A Q hex.exchange.nonempty_left (p.coord w) = extend v (x : Fin 5 → ℝ) 0 := by
    funext b
    simp only [transfer, hμ]
    have hcA : A.card = 4 := by simp [hA]
    by_cases hb : ∃ a, v a = b
    · obtain ⟨a, rfl⟩ := hb
      rw [v.injective.extend_apply]
      induction a using Fin.lastCases with
      | last =>
        have hnA : v (Fin.last 4) ∉ A := fun h => by
          obtain ⟨a, -, ha⟩ := Finset.mem_map.1 (hA ▸ h)
          exact Fin.castSucc_ne_last a (v.injective ha)
        have h0 : p.coord w (v (Fin.last 4)) = 0 := by
          rw [hp]
          exact Function.extend_apply' _ _ _ fun ⟨a, ha⟩ =>
            Fin.castSucc_ne_last a (v.injective ha)
        rw [h0, if_neg hnA, if_pos (hQ ▸ Finset.mem_singleton_self _), hcA, hQ, Finset.card_singleton]
        push_cast
        ring
      | cast a =>
        have ha : v a.castSucc ∈ A := hA ▸ Finset.mem_map.2 ⟨a, Finset.mem_univ _, rfl⟩
        rw [if_pos ha, if_neg (Finset.disjoint_left.1 hex.exchange.disjoint ha), hpv]
        ring
    · have h1 : b ∉ A := fun h => hb (by
        obtain ⟨a, -, ha⟩ := Finset.mem_map.1 (hA ▸ h)
        exact ⟨_, ha⟩)
      have h2 : b ∉ Q := fun h => hb ⟨4, (Finset.mem_singleton.1 (hQ ▸ h)).symm⟩
      rw [if_neg h1, if_neg h2, hp, Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hb ⟨_, ha⟩,
        Function.extend_apply' _ _ _ hb]
      simp
  rw [← hz', ← hw, ← hzw, q.coord_injective ((hq.trans e.symm).trans hz.symm)]

end NamedTriangulation

namespace SurgeryHQFT

variable {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {A : Type (v + 1)}
  [Category.{v} A] [Preadditive A] [MonoidalCategory A] [MonoidalPreadditive A]
  [RightRigidCategory A] [PivotalCategoryB A] [Linear k A] [MonoidalLinear k A] {γ : Grading G A}
  [BraidedCategory (γ.component 1).FullSubcategory]
  [RigidCategory (γ.component 1).FullSubcategory]
  (c : ∀ g, (γ.component g).FullSubcategory) (N : NeutralBraiding A)
  (hN : ∀ {Y : A}, γ.component 1 Y → N.mem Y)
  {S S' : DecoratedSurface (γ.component 1).FullSubcategory}
  {V : BordismB S.surface S'.surface}

section Reindex

variable {T T' : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
  {σ : Fin T.card ≃ Fin T'.card} (hre : TetraSystem.IsReindex T T' σ)
  {L : Labelling G T} {L' : Labelling G T'}
  (hdeg : ∀ t a b, a < b → L'.deg (σ t) a b = L.deg t a b)

omit [IsAlgClosed k] [Linear k A] [MonoidalLinear k A]
  [BraidedCategory (γ.component 1).FullSubcategory]
  [RigidCategory (γ.component 1).FullSubcategory] in
include hdeg in
private theorem obj_reindex [RightRigidCategory (γ.component 1).FullSubcategory]
    (a : Fin T.card × Fin 4) :
    (L'.data c N hN).obj (σ a.1, a.2) = (L.data c N hN).obj a :=
  faceColour_congr c (L'.trans _) (L.trans _) (hdeg a.1) a.2

omit [IsAlgClosed k] [MonoidalLinear k A] [BraidedCategory (γ.component 1).FullSubcategory] in
include hre hdeg in
/-- Labelled systems counted in two orders are data of a value together. -/
theorem Labelling.isValueData_of_reindex (hv : IsValueData V (L.data c N hN)) :
    IsValueData V (L'.data c N hN) := by
  refine ⟨fun a ha => ?_, hre.marksMatch (obj_reindex c N hN hdeg) hv.marksMatch⟩
  obtain ⟨a, rfl⟩ := TetraSystem.IsReindex.exists_face (σ := σ) a
  simp only [hre.chart]
  exact hv.free_smooth a ((hre.mate_eq_none a).1 ha)

omit [IsAlgClosed k] [MonoidalLinear k A] [BraidedCategory (γ.component 1).FullSubcategory] in
include hre hdeg in
/-- Labelled systems counted in two orders are data of a value together. -/
theorem Labelling.isValueData_iff_of_reindex :
    IsValueData V (L'.data c N hN) ↔ IsValueData V (L.data c N hN) :=
  ⟨Labelling.isValueData_of_reindex c N hN hre.symm fun t a b hab => by
      simpa using (hdeg (σ.symm t) a b hab).symm,
    Labelling.isValueData_of_reindex c N hN hre hdeg⟩

omit [IsAlgClosed k] [MonoidalLinear k A] in
include hre hdeg in
/-- Labelled systems counted in two orders have the same maps. -/
theorem Labelling.isGraphMap_iff_of_reindex {θ : 𝟭 (γ.component 1).FullSubcategory ≅ 𝟭 _} {D₀ : k}
    (Z : RTTheory k θ D₀) {n : ℤ} (f : Z.obj S ⟶ Z.obj S') :
    (L'.data c N hN).IsGraphMap Z.map n f ↔ (L.data c N hN).IsGraphMap Z.map n f := by
  have hc : ∀ t, Arrow.mk ((L'.data c N hN).coupon (σ t)) = Arrow.mk ((L.data c N hN).coupon t) :=
    fun t => tetraCoupon_congr c N hN (L'.trans _) (L.trans _) (hre t).2 (hdeg t)
  refine ⟨fun hf => hre.symm.isGraphMap (fun a => ?_) (fun t => ?_) hf,
    fun hf => hre.isGraphMap (obj_reindex c N hN hdeg) hc hf⟩
  · simpa using (obj_reindex c N hN hdeg (σ.symm a.1, a.2)).symm
  · exact (hc (σ.symm t)).symm.trans (by rw [Equiv.apply_symm_apply])

end Reindex

variable {c N hN} {θ : 𝟭 (γ.component 1).FullSubcategory ≅ 𝟭 _} {hθ : TensorCat.IsModular k θ}
  {D₀ : k}

variable {p q : NamedTriangulation V.carrier ℕ} {A₀ Q : Finset ℕ}
  {ε : p.T.Simplex 3 → ℤˣ} {ε' : q.T.Simplex 3 → ℤˣ} {D D' : ℕ → ℕ → G}
  (hex : p.IsExchangeOf q A₀ Q) (hadm : Pachner.IsAdmissible (some 4) p.faces A₀ Q)
  (hage : ∀ a b, {a, b} ∈ p.faces → {a, b} ∈ q.faces → D' a b = D a b)
  {v : Fin 5 ↪ ℕ} (hv : A₀ ∪ Q = Finset.univ.map v)
  (hA : A₀ = Finset.univ.map (Fin.castSuccEmb.trans v)) (hQ : Q = {v 4})

omit [IsAlgClosed k] [Field k] [Linear k A] [MonoidalLinear k A] [Preadditive A]
  [MonoidalPreadditive A] [RightRigidCategory A] [PivotalCategoryB A] in
include hQ in
/-- The pairs on the five places that contain a new last vertex. -/
theorem pairsOn_new : pairsOn v Q = Finset.univ.map
    ⟨fun i : Fin 4 => (i.castSucc, (4 : Fin 5)),
      fun _ _ h => Fin.castSucc_injective _ (congrArg Prod.fst h)⟩ := by
  ext ⟨a, b⟩
  simp only [pairsOn, hQ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton, v.injective.eq_iff]
  constructor
  · rintro ⟨hab, rfl | rfl⟩
    · exact absurd hab (not_lt.2 (Fin.le_last b))
    · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hab.ne
      exact ⟨i, rfl⟩
  · rintro ⟨i, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact ⟨Fin.castSucc_lt_last i, Or.inr rfl⟩

omit [MonoidalPreadditive A] [RightRigidCategory A] [PivotalCategoryB A]
  [BraidedCategory (γ.component 1).FullSubcategory]
  [RigidCategory (γ.component 1).FullSubcategory] in
include hex hadm hage hv hA hQ in
/-- **The subdivision at the centre, counted as the triangulation after the move.** -/
theorem exists_reindex_star {hεp hεq} {hflat hflat'}
    {sp : p.T.Simplex 3} (hsp : p.name ∘ sp.vertex = v ∘ Fin.castSucc)
    {sq : Fin 4 → q.T.Simplex 3} (hsq : ∀ i, q.name ∘ (sq i).vertex = v ∘ i.castSucc.succAbove)
    {σ₀ : Bool} (hσp : (ε sp == -1) = !σ₀)
    (hσq : ∀ i : Fin 4, (ε' (sq i) == -1) = xor σ₀ (decide (Odd (i : ℕ))))
    (hag : Agree A₀ Q (push p.name (signedTuples p.T ε)) (push q.name (signedTuples q.T ε')))
    {t₀ : Fin (TetraSystem.ofTriangulation p.T ε hεp).card}
    (hsym : (Fintype.equivFin (p.T.Simplex 3)).symm t₀ = sp)
    {T' : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {L' : Labelling G T'}
    {star : Fin 4 ↪ Fin T'.card}
    {other : {t : Fin (TetraSystem.ofTriangulation p.T ε hεp).card // t ≠ t₀} ↪ Fin T'.card}
    (hcov : ∀ t, t ∈ range star ∨ t ∈ range other) (hne : ∀ i t, star i ≠ other t)
    (hcstar : ∀ i y, T'.cell (star i) y =
      (TetraSystem.ofTriangulation p.T ε hεp).cell t₀ (toCentre (point i.castSucc y)))
    (hpstar : ∀ i : Fin 4, T'.positive (star i) =
      xor ((TetraSystem.ofTriangulation p.T ε hεp).positive t₀) (decide (Even (i : ℕ))))
    (hcother : ∀ t, T'.cell (other t) = (TetraSystem.ofTriangulation p.T ε hεp).cell t)
    (hpother : ∀ t, T'.positive (other t) = (TetraSystem.ofTriangulation p.T ε hεp).positive t)
    (hdstar : ∀ (i : Fin 4) a b, a < b → L'.deg (star i) a b =
      D' (v (i.castSucc.succAbove b)) (v (i.castSucc.succAbove a)))
    (hdother : ∀ t, L'.deg (other t) =
      (triangulationLabelling p.T ε hεp (p.degrees D) hflat).deg t) :
    ∃ σ : Fin T'.card ≃ Fin (TetraSystem.ofTriangulation q.T ε' hεq).card,
      TetraSystem.IsReindex T' (TetraSystem.ofTriangulation q.T ε' hεq) σ ∧
      ∀ x a b, a < b →
        (triangulationLabelling q.T ε' hεq (q.degrees D') hflat').deg (σ x) a b = L'.deg x a b := by
  classical
  have hK := p.isFiniteComplex_faces
  have hadmq : Pachner.IsAdmissible (some 4) q.faces Q A₀ := fun d hd =>
    ⟨by rw [Nat.add_comm, (hadm d hd).1], fun w h1 h2 hm => (hadm d hd).2 w h2 h1
      ((hex.exchange.union_mem_exchange_iff_of_disjoint hK h2 h1).1 (hex.faces_eq ▸ hm))⟩
  have hv' : Q ∪ A₀ = Finset.univ.map v := by rw [Finset.union_comm, hv]
  let four : Fin 1 ↪ Fin 5 := ⟨fun _ => 4, fun a b _ => Subsingleton.elim a b⟩
  have hfour : ∀ l, l ∈ range four ↔ v l ∈ Q := fun l => by
    rw [hQ, Finset.mem_singleton, v.injective.eq_iff]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩
  have hcs : ∀ l, l ∈ range Fin.castSuccEmb ↔ v l ∈ A₀ := fun l => by
    rw [hA, Finset.mem_map]
    exact ⟨fun ⟨a, ha⟩ => ⟨a, Finset.mem_univ _, congrArg v ha⟩,
      fun ⟨a, _, ha⟩ => ⟨a, v.injective ha⟩⟩
  have hsp4 : ∀ _ : Fin 1, p.name ∘ sp.vertex = v ∘ (4 : Fin 5).succAbove := fun _ =>
    hsp.trans (congrArg (v ∘ ·) Fin.succAbove_last).symm
  have hpedge : ∀ (s : p.T.Simplex 3) i j, {p.name (s.vertex i), p.name (s.vertex j)} ∈ p.faces :=
    fun s i j => hK.mem_of_subset (p.image_name_mem_faces s) (Finset.insert_subset
      (Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem _ _ _))
      (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem _ _ _))))
  have hstar₀ : ∀ r : p.T.Simplex 3, A₀ ⊆ r.1.image p.name → r = sp := fun r hr =>
    let ⟨_, ha⟩ := p.exists_eq_star (s := fun _ : Fin 1 => sp) (missing := four) hadm hv hfour hsp4 hr
    ha.symm
  -- the two countings
  have hfar : ∀ t : {t : Fin (TetraSystem.ofTriangulation p.T ε hεp).card // t ≠ t₀},
      ∃ r : q.T.Simplex 3, q.name ∘ r.vertex =
        p.name ∘ ((Fintype.equivFin (p.T.Simplex 3)).symm t.1).vertex ∧
        ¬Q ⊆ r.1.image q.name := fun t => by
    refine hex.exists_simplex_right _ fun hsub => t.2 ?_
    exact (Fintype.equivFin (p.T.Simplex 3)).symm.injective ((hstar₀ _ hsub).trans hsym.symm)
  choose fq hfqn hfqQ using hfar
  have hQsq : ∀ i, Q ⊆ (sq i).1.image q.name := fun i => by
    rw [hQ, Finset.singleton_subset_iff, ← q.image_name_vertex, hsq]
    exact Finset.mem_image.2 ⟨Fin.last 3, Finset.mem_univ _, congrArg v
      (by fin_cases i <;> rfl)⟩
  have hAsp : A₀ ⊆ sp.1.image p.name := by
    rw [hA, ← p.image_name_vertex, hsp, Finset.map_eq_image]
    exact subset_rfl
  let F : Fin 4 ⊕ {t // t ≠ t₀} → Fin T'.card := Sum.elim star other
  let F' : Fin 4 ⊕ {t // t ≠ t₀} → q.T.Simplex 3 := Sum.elim sq fq
  have hF : Bijective F := by
    refine ⟨?_, fun t => ?_⟩
    · rintro (i | t) (i' | t') h
      · exact congrArg Sum.inl (star.injective h)
      · exact absurd h (hne i t')
      · exact absurd h.symm (hne i' t)
      · exact congrArg Sum.inr (other.injective h)
    · rcases hcov t with ⟨i, rfl⟩ | ⟨s, rfl⟩
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr s, rfl⟩
  have hF' : Bijective F' := by
    refine ⟨?_, fun r => ?_⟩
    · rintro (i | t) (i' | t') h <;> simp only [F', Sum.elim_inl, Sum.elim_inr] at h
      · have := (hsq i).symm.trans ((congrArg (fun s : q.T.Simplex 3 => ⇑q.name ∘ ⇑s.vertex) h).trans
          (hsq i'))
        exact congrArg Sum.inl (Fin.castSucc_injective _ (Fin.succAbove_left_injective
          (funext fun j => v.injective (congrFun this j))))
      · exact absurd (h ▸ hQsq i) (hfqQ t')
      · exact absurd (h.symm ▸ hQsq i') (hfqQ t)
      · have := (hfqn t).symm.trans ((congrArg (fun s : q.T.Simplex 3 => ⇑q.name ∘ ⇑s.vertex) h).trans
          (hfqn t'))
        exact congrArg Sum.inr (Subtype.ext ((Fintype.equivFin (p.T.Simplex 3)).symm.injective
          (p.eq_of_name_comp_eq this)))
    · by_cases hr : Q ⊆ r.1.image q.name
      · obtain ⟨i, hi⟩ := q.exists_eq_star hadmq hv' hcs hsq hr
        exact ⟨Sum.inl i, hi⟩
      · obtain ⟨s, hs, hsA⟩ := hex.exists_simplex_left r hr
        refine ⟨Sum.inr ⟨Fintype.equivFin (p.T.Simplex 3) s, fun e => hsA ?_⟩,
          q.eq_of_name_comp_eq ?_⟩
        · rwa [show s = sp from (Equiv.eq_symm_apply _).2 e |>.trans hsym]
        · rw [show F' (Sum.inr _) = fq _ from rfl, hfqn, Equiv.symm_apply_apply, hs]
  let σ : Fin T'.card ≃ Fin (TetraSystem.ofTriangulation q.T ε' hεq).card :=
    (Equiv.ofBijective F hF).symm.trans
      ((Equiv.ofBijective F' hF').trans (Fintype.equivFin (q.T.Simplex 3)))
  have hσ : ∀ x, (Fintype.equivFin (q.T.Simplex 3)).symm (σ (F x)) = F' x := fun x => by
    show (Fintype.equivFin (q.T.Simplex 3)).symm (Fintype.equivFin (q.T.Simplex 3)
      (F' ((Equiv.ofBijective F hF).symm (F x)))) = F' x
    rw [Equiv.symm_apply_apply, Equiv.ofBijective_symm_apply_apply]
  have hsign : ∀ t, ε' (fq t) = ε ((Fintype.equivFin (p.T.Simplex 3)).symm t.1) := fun t => by
    set s := (Fintype.equivFin (p.T.Simplex 3)).symm t.1
    have h₁ := hag (q.name ∘ (fq t).vertex) (fun h => t.2 ?_)
      (by rw [q.image_name_vertex]; exact hfqQ t)
    · rw [show q.name ∘ (fq t).vertex = p.name ∘ s.vertex ∘ (1 : Equiv.Perm (Fin 4)) from hfqn t,
        push_signedTuples_vertex_comp,
        show p.name ∘ s.vertex ∘ (1 : Equiv.Perm (Fin 4)) =
          q.name ∘ (fq t).vertex ∘ (1 : Equiv.Perm (Fin 4)) from (hfqn t).symm,
        push_signedTuples_vertex_comp] at h₁
      exact Units.ext (by simpa using h₁)
    · rw [hfqn, p.image_name_vertex] at h
      exact (Fintype.equivFin (p.T.Simplex 3)).symm.injective ((hstar₀ _ h).trans hsym.symm)
  have hre : TetraSystem.IsReindex T' (TetraSystem.ofTriangulation q.T ε' hεq) σ := by
    intro x
    obtain ⟨x, rfl⟩ := hF.2 x
    refine ⟨ContinuousMap.ext fun y => ?_, ?_⟩
    · show ((Fintype.equivFin (q.T.Simplex 3)).symm (σ (F x))).toSingular y = _
      rw [hσ]
      rcases x with i | t
      · refine (hex.toSingular_star_new hA hQ hsp (fun i => hsq i) i y).trans ?_
        rw [← hsym]
        exact (hcstar i y).symm
      · exact (DFunLike.congr_fun (q.toSingular_eq_of_names hex.coincide.symm (hfqn t)) y).trans
          (DFunLike.congr_fun (hcother t) y).symm
    · show (ε' ((Fintype.equivFin (q.T.Simplex 3)).symm (σ (F x))) == -1) = _
      rw [hσ]
      rcases x with i | t
      · refine Eq.trans ?_ (hpstar i).symm
        show (ε' (sq i) == -1) = xor (ε ((Fintype.equivFin (p.T.Simplex 3)).symm t₀) == -1) _
        rw [hsym, hσp, hσq i]
        fin_cases i <;> cases σ₀ <;> decide
      · refine Eq.trans ?_ (hpother t).symm
        exact congrArg (fun u : ℤˣ => u == -1) (hsign t)
  have hdeg : ∀ x a b, a < b → (triangulationLabelling q.T ε' hεq (q.degrees D') hflat').deg (σ x) a b = L'.deg x a b := by
    intro x a b hab
    obtain ⟨x, rfl⟩ := hF.2 x
    show D' (q.name (((Fintype.equivFin (q.T.Simplex 3)).symm (σ (F x))).vertex b))
      (q.name (((Fintype.equivFin (q.T.Simplex 3)).symm (σ (F x))).vertex a)) = _
    rw [hσ]
    rcases x with i | t
    · refine Eq.trans ?_ (hdstar i a b hab).symm
      exact congrArg₂ D' (congrFun (hsq i) b) (congrFun (hsq i) a)
    · show _ = L'.deg (other t) a b
      rw [hdother]
      have ha := congrFun (hfqn t) a
      have hb := congrFun (hfqn t) b
      simp only [Function.comp_apply] at ha hb
      show D' (q.name ((fq t).vertex b)) (q.name ((fq t).vertex a)) =
        D (p.name (((Fintype.equivFin (p.T.Simplex 3)).symm t.1).vertex b))
          (p.name (((Fintype.equivFin (p.T.Simplex 3)).symm t.1).vertex a))
      rw [ha, hb]
      refine hage _ _ (hpedge _ b a) ?_
      rw [← ha, ← hb]
      exact q.isFiniteComplex_faces.mem_of_subset (q.image_name_mem_faces (fq t))
        (Finset.insert_subset (Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem _ _ _))
          (Finset.singleton_subset_iff.2
            (Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem _ _ _))))
  exact ⟨σ, hre, hdeg⟩

/-- **A move that puts in a new vertex keeps the value.** -/
theorem triangulationValue_move_new (Z : RTTheory k θ D₀)
    (hD₀ : D₀ ^ 2 = TensorCat.premodularDim k θ) (hdim : ∀ g, colourDim (k := k) c g ≠ 0)
    (hpillow : ∀ (σ : Bool) (g : Fin 5 → Fin 5 → G) hg, HasPillowBall k c N hN hθ σ g hg)
    (hball : ∀ (σ : Bool) (g : Fin 5 → Fin 5 → G) hg, HasMoveBall k c N hN hθ σ {1, 4} g hg)
    {p q : NamedTriangulation V.carrier ℕ} {A₀ Q : Finset ℕ}
    {ε : p.T.Simplex 3 → ℤˣ} {ε' : q.T.Simplex 3 → ℤˣ} {D D' : ℕ → ℕ → G}
    (hex : p.IsExchangeOf q A₀ Q) (hadm : Pachner.IsAdmissible (some 4) p.faces A₀ Q)
    (hQ1 : Q.card = 1)
    (hbd : ∀ z, (∀ a ∈ A₀, p.coord z a ≠ 0) →
      p.T.toHomeomorph z ∉ (𝓡∂ (2 + 1)).boundary V.carrier)
    (hε : Manifold.IsFundamentalCycle V.orientation (p.T.signedChain ε))
    (hε' : Manifold.IsFundamentalCycle V.orientation (q.T.signedChain ε'))
    (hag : Agree A₀ Q (push p.name (signedTuples p.T ε)) (push q.name (signedTuples q.T ε')))
    (hD : ∀ s ∈ p.faces, IsFlatOn D (s : Set ℕ)) (hD' : ∀ s ∈ q.faces, IsFlatOn D' (s : Set ℕ))
    (hage : ∀ a b, {a, b} ∈ p.faces → {a, b} ∈ q.faces → D' a b = D a b) (n : ℤ) :
    triangulationValue c N hN V Z.map n q.T ε' (q.degrees D') =
      triangulationValue c N hN V Z.map n p.T ε (p.degrees D) := by
  classical
  have hK := p.isFiniteComplex_faces
  have hcard := (hadm 4 rfl).1
  obtain ⟨v, hv, hop, hoq, hlast, -⟩ := hex.exists_order hadm
  have hQ : Q = {v 4} := by
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hQ1
    rw [Finset.mem_singleton.1 (hlast hQ1)]
  have hA4 : ∀ a, v a ∈ A₀ ↔ a ≠ 4 := fun a => by
    refine ⟨fun h e => Finset.disjoint_left.1 hex.exchange.disjoint h (by rw [hQ, e]; simp),
      fun h => (Finset.mem_union.1 (hv ▸ Finset.mem_map_of_mem v (Finset.mem_univ a))).resolve_right
        fun h' => h (v.injective (Finset.mem_singleton.1 (hQ ▸ h')))⟩
  have hA : A₀ = Finset.univ.map (Fin.castSuccEmb.trans v) := by
    refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm
    · obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
      exact (hA4 _).2 (Fin.castSucc_ne_last a)
    · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
      omega
  -- small sets of the five vertices are faces after the move
  have hsmall : ∀ t : Finset ℕ, t ⊆ A₀ ∪ Q → t.card ≤ 3 → t ∈ q.faces := fun t ht ht3 => by
    rw [hex.faces_eq]
    refine ⟨fun hA => by have := Finset.card_le_card hA; omega, Or.inr ?_⟩
    rw [Finset.union_eq_left.2 fun x hx => (Finset.mem_union.1
      (ht (Finset.mem_sdiff.1 hx).1)).resolve_right (Finset.mem_sdiff.1 hx).2]
    exact hex.exchange.mem
  let g : Fin 5 → Fin 5 → G := fun a b => D' (v b) (v a)
  have hg : ∀ a b d, a < b → b < d → g a d = g a b * g b d := fun a b d _ _ => by
    exact hD' _ (hsmall {v a, v b, v d} (by rw [hv]; simp [Finset.insert_subset_iff])
      Finset.card_le_three) (v d) (by simp) (v b) (by simp) (v a) (by simp)
  have hqpair : ∀ a b, ({v a, v b} : Finset ℕ) ∈ q.faces := fun a b =>
    hsmall _ (by rw [hv]; simp [Finset.insert_subset_iff]) (Finset.card_le_two.trans (by norm_num))
  -- the tetrahedra of the two stars
  have hexq : Pachner.IsExchange q.faces Q A₀ := hex.faces_eq ▸ hex.exchange.symm hK
  have hadmq : Pachner.IsAdmissible (some 4) q.faces Q A₀ := fun d hd =>
    ⟨by rw [Nat.add_comm, (hadm d hd).1], fun w h1 h2 hm => (hadm d hd).2 w h2 h1
      ((hex.exchange.union_mem_exchange_iff_of_disjoint hK h2 h1).1 (hex.faces_eq ▸ hm))⟩
  have hv' : Q ∪ A₀ = Finset.univ.map v := by rw [Finset.union_comm, hv]
  let four : Fin 1 ↪ Fin 5 := ⟨fun _ => 4, fun a b _ => Subsingleton.elim a b⟩
  have hfour : ∀ l, l ∈ range four ↔ v l ∈ Q := fun l => by
    rw [hQ, Finset.mem_singleton, v.injective.eq_iff]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩
  have hcs : ∀ l, l ∈ range Fin.castSuccEmb ↔ v l ∈ A₀ := fun l => by
    rw [hA4]
    exact Fin.exists_castSucc_eq
  obtain ⟨sp', hsp'⟩ := p.exists_star_simplices hex.exchange hv hfour hop
  obtain ⟨sq, hsq⟩ := q.exists_star_simplices hexq hv' hcs hoq
  set sp := sp' 0 with hspdef
  have hsp : p.name ∘ sp.vertex = v ∘ Fin.castSucc :=
    (hsp' 0).trans (congrArg (v ∘ ·) Fin.succAbove_last)
  obtain ⟨σ₀, hσp, hσq⟩ := hex.exists_star_signs hadm hbd hε hε' hv
  have hflat : ∀ (u : NamedTriangulation V.carrier ℕ) (E : ℕ → ℕ → G),
      (∀ s ∈ u.faces, IsFlatOn E (s : Set ℕ)) →
      ∀ s ∈ u.T.faces, IsFlatOn (u.degrees E) (s : Set _) := fun u E hE s hs a ha b hb d hd =>
    hE (s.image u.name) ⟨s, Or.inr hs, rfl⟩ _ (Finset.mem_image_of_mem _ ha) _
      (Finset.mem_image_of_mem _ hb) _ (Finset.mem_image_of_mem _ hd)
  set Lp := triangulationLabelling p.T ε hε.2.1 (p.degrees D) (hflat p D hD)
  set Lq := triangulationLabelling q.T ε' hε'.2.1 (q.degrees D') (hflat q D' hD')
  set t₀ : Fin (TetraSystem.ofTriangulation p.T ε hε.2.1).card :=
    Fintype.equivFin (p.T.Simplex 3) sp with ht₀
  have hsym : (Fintype.equivFin (p.T.Simplex 3)).symm t₀ = sp := Equiv.symm_apply_apply _ _
  have hpedge : ∀ (s : p.T.Simplex 3) i j, {p.name (s.vertex i), p.name (s.vertex j)} ∈ p.faces :=
    fun s i j => hK.mem_of_subset (p.image_name_mem_faces s) (Finset.insert_subset
      (Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem _ _ _))
      (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem _ _ _))))
  obtain ⟨T', L', star, other, hcov, hne, hcstar, hpstar, hcother, hpother, hdstar, hdother, -,
      hvd, hmap⟩ :=
    exists_starTetra (c := c) (hN := hN) Z hD₀ hpillow hball (isOriented_ofTriangulation hε) Lp t₀
      g hg fun a b hab => by
        show p.degrees D (((Fintype.equivFin (p.T.Simplex 3)).symm t₀).vertex b)
          (((Fintype.equivFin (p.T.Simplex 3)).symm t₀).vertex a) = D' (v b.castSucc) (v a.castSucc)
        rw [hsym]
        have ha := congrFun hsp a
        have hb := congrFun hsp b
        simp only [Function.comp_apply] at ha hb
        have hm := hpedge sp b a
        rw [hb, ha] at hm
        show D (p.name (sp.vertex b)) (p.name (sp.vertex a)) = _
        rw [ha, hb, hage _ _ hm (hqpair _ _)]
  obtain ⟨σ, hre, hdeg⟩ := exists_reindex_star (hflat := hflat p D hD)
    (hflat' := hflat q D' hD') (hεq := hε'.2.1) hex hadm hage hv hA hQ hsp (fun i => hsq i) (σ₀ := σ₀)
    ((hσp sp 4 (hsp' 0)).trans (by cases σ₀ <;> rfl)) (fun i => hσq (sq i) _ (hsq i)) hag hsym
    hcov hne hcstar hpstar hcother hpother hdstar hdother
  -- the products over the edges
  set K := ∏ i : Fin 4, colourDim (k := k) c (g i.castSucc 4)
  have hcommon : ∀ i j i' j', p.name i = q.name i' → p.name j = q.name j' →
      {i, j} ∈ p.T.faces → {i', j'} ∈ q.T.faces → q.degrees D' i' j' = p.degrees D i j :=
    fun i j i' j' hi hj hm hm' => by
      simp only [NamedTriangulation.degrees, hi, hj]
      exact hage _ _ ⟨{i, j}, Or.inr hm, by simp [hi, hj]⟩ ⟨{i', j'}, Or.inr hm', by simp⟩
  have hgp : ∀ i j a b, p.name i = v a → p.name j = v b → {i, j} ∈ p.T.faces → a < b →
      p.degrees D j i = g a b := fun i j a b hi hj hm _ => by
    simp only [NamedTriangulation.degrees, g, hi, hj]
    exact (hage _ _ ⟨{i, j}, Or.inr hm, by simp [Finset.pair_comm, hi, hj]⟩ (hqpair _ _)).symm
  have hgq : ∀ i j a b, q.name i = v a → q.name j = v b → {i, j} ∈ q.T.faces → a < b →
      q.degrees D' j i = g a b := fun i j a b hi hj _ _ => by
    simp only [NamedTriangulation.degrees, g, hi, hj]
  have hedge := edgeProduct_exchange (colourDim (k := k) c) hex hadm hcommon hv hop hoq hgp hgq
  have hpA : pairsOn v A₀ = ∅ := Finset.filter_eq_empty_iff.2 fun x _ hx => by
    have := (Finset.card_le_card hx.2).trans Finset.card_le_two
    omega
  rw [hpA, pairsOn_new hQ, Finset.prod_empty, mul_one, Finset.prod_map] at hedge
  replace hedge : edgeProduct (colourDim (k := k) c) q.T (q.degrees D') =
      edgeProduct (colourDim (k := k) c) p.T (p.degrees D) * K := hedge
  have hK0 : K ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hdim _
  have hZ := Z.isGraphTQFT.1
  ext x
  constructor
  · rintro ⟨h₁, h₂, hv₁, f', hf', rfl⟩
    have hv₀ : IsValueData V (Lp.data c N hN) :=
      hvd.1 ((Labelling.isValueData_iff_of_reindex c N hN hre hdeg).1 hv₁)
    obtain ⟨f, hf, hKf⟩ := hmap hv₀ n
    refine ⟨hε, hflat p D hD, hv₀, f, hf, ?_⟩
    rw [((Labelling.isGraphMap_iff_of_reindex c N hN hre hdeg Z f').1 hf').eq hZ hKf, hedge,
      smul_smul, mul_inv, mul_assoc, inv_mul_cancel₀ hK0, mul_one]
  · rintro ⟨h₁, h₂, hv₀, f', hf', rfl⟩
    obtain ⟨f, hf, hKf⟩ := hmap hv₀ n
    refine ⟨hε', hflat q D' hD',
      (Labelling.isValueData_iff_of_reindex c N hN hre hdeg).2 (hvd.2 hv₀), K • f,
      (Labelling.isGraphMap_iff_of_reindex c N hN hre hdeg Z _).2 hKf, ?_⟩
    rw [hf'.eq hZ hf, hedge, smul_smul, mul_inv, mul_assoc, inv_mul_cancel₀ hK0, mul_one]

end SurgeryHQFT

end DefectTQFT

end
