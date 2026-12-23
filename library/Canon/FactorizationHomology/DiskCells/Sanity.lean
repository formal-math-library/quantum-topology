import Canon.FactorizationHomology.DiskCells
import Canon.Lemmas.InfinityCat.OperadicNerveDegenerate

/-!
# Tests for the cells of the oriented disks given by embeddings of planes

* values: an embedding of planes is, as a morphism of families, the index map together with
  oriented embeddings that are the given maps in the coordinates of the planes
  (`PlanesEmbedding.index_toHom`, `PlanesEmbedding.toHom_apply`); distinct embeddings give
  distinct morphisms and distinct edges (`PlanesEmbedding.toHom_injective`,
  `embeddingEdge_injective`); the identity gives the degenerate edge at the planes
  (`embeddingEdge_refl`); the edge is the edge of disks of that morphism and goes from `m`
  planes to `n` planes (`embeddingEdge_eq_edge`, `δ_one_embeddingEdge`, `δ_zero_embeddingEdge`);
* laws: composition is associative and unital, and goes to composition
  (`PlanesEmbedding.comp_assoc`, `PlanesEmbedding.refl_comp`, `PlanesEmbedding.comp_refl`,
  `PlanesEmbedding.toHom_comp`);
* the faces of the simplex of an isotopy are the first embedding, the second and the origin of
  the isotopy (`δ_two_isotopySimplex`, `δ_zero_isotopySimplex`, `δ_one_isotopySimplex`, and for
  the two special cases `δ_one_compositeSimplex`, `δ_two_homotopySimplex`,
  `δ_one_homotopySimplex`), and the simplex determines the isotopy
  (`apply_of_isotopySimplex_eq`): its homotopy at the time `t` is `H t` in coordinates
  (`isotopySimplex_components`);
* examples: the two halves of the plane, with disjoint images, an embedding that is not analytic,
  and the half-turn, whose simplex is not that of a constant isotopy (`halves_map_fst`,
  `exists_half_plane`, `exists_squeeze`, `exists_halves`, `homotopySimplex_halfTurn_ne`); turning
  the two halves carries them to the halves followed by the rotation by `π`, a different edge
  (`δ_isotopySimplex_turningHalves`, `embeddingEdge_halves_halfTurn_ne`);
* any number of planes embeds in a plane as a row of strips, and embeddings can be put side by
  side, the disjoint union (`exists_row`, `exists_juxtaposition`);
* non-examples: the reflection, a constant map, and two planes sent to one plane by the identity
  are no embeddings, and nothing embeds a plane in no plane
  (`not_exists_reflection`, `not_exists_constant`, `not_exists_two_identities`,
  `isEmpty_planesEmbedding_zero`), while two planes may go by the identity to two planes
  (`exists_two_identities`).
-/

namespace FactorizationHomology.Disk2Op

universe u

open scoped Manifold ContDiff Topology
open Module CategoryTheory Simplicial Opposite
open InfinityCat InfinityCat.OperadicNerve

noncomputable section


namespace PlanesEmbedding

variable {j l m n : ℕ}

theorem index_toHom (f : PlanesEmbedding m n) (i : Fin m) :
    Fam.Hom.index f.toHom.{u} i = some (f.index i) :=
  rfl

/-- The component of the morphism on the `i`-th plane is an oriented embedding into the plane
`index i` that is `map i` in coordinates. -/
theorem toHom_apply (f : PlanesEmbedding m n) (i : Fin m) :
    ∃ φ : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
      f.toHom.{u}.1 i = Sum.inr ⟨f.index i, φ⟩ ∧
        ∀ p, ModelDisk.toPlane ((Surface.forget false).map φ (ModelDisk.ofPlane p)) = f.map i p :=
  ⟨Surface.planeHom (f.map i) (f.smooth i) (f.injective i) (f.positive i), rfl, fun _ => rfl⟩

theorem toHom_injective :
    Function.Injective (toHom.{u} : PlanesEmbedding m n → _) := by
  intro f g h
  have h1 : ∀ i, f.index i = g.index i ∧ f.map i = g.map i := by
    intro i
    obtain ⟨hi, hφ⟩ := Sigma.mk.inj (Sum.inr.inj (congrArg (fun φ => φ.1 i) h))
    refine ⟨hi, funext fun p => ?_⟩
    exact congrArg (fun φ : Surface.plane.{u} false ⟶ Surface.plane.{u} false =>
      ModelDisk.toPlane ((Surface.forget false).map φ (ModelDisk.ofPlane p))) (eq_of_heq hφ)
  exact ext' (funext fun i => (h1 i).1) (funext fun i => (h1 i).2)

theorem comp_assoc (e : PlanesEmbedding j l) (f : PlanesEmbedding l m) (g : PlanesEmbedding m n) :
    (e.comp f).comp g = e.comp (f.comp g) :=
  ext' rfl rfl

theorem refl_comp (f : PlanesEmbedding m n) : (PlanesEmbedding.refl m).comp f = f :=
  ext' rfl rfl

theorem comp_refl (f : PlanesEmbedding m n) : f.comp (PlanesEmbedding.refl n) = f :=
  ext' rfl rfl

theorem comp_map (f : PlanesEmbedding l m) (g : PlanesEmbedding m n) (i : Fin l)
    (p : EuclideanSpace ℝ (Fin 2)) :
    (f.comp g).index i = g.index (f.index i) ∧
      (f.comp g).map i p = g.map (f.index i) (f.map i p) :=
  ⟨rfl, rfl⟩

end PlanesEmbedding

variable {l m n : ℕ}

/-- Whatever morphism of families the edge of an embedding comes from, that morphism sends the
`i`-th plane into the plane `index i`, by `map i` in coordinates. -/
theorem embeddingEdge_components (f : PlanesEmbedding m n) (F : planes.{u} m ⟶ planes.{u} n)
    (h : (embeddingEdge f).1 = OperadicNerve.edge F) (i : Fin m) :
    Fam.Hom.index F i = some (f.index i) ∧
      ∃ φ : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
        F.1 i = Sum.inr ⟨f.index i, φ⟩ ∧
          ∀ p, ModelDisk.toPlane ((Surface.forget false).map φ (ModelDisk.ofPlane p)) =
            f.map i p := by
  obtain rfl : f.toHom = F := OperadicNerve.edge_injective h
  exact ⟨rfl, PlanesEmbedding.toHom_apply f i⟩

/-- The edge of an embedding is the edge of disks of its morphism of families. -/
theorem embeddingEdge_eq_edge (f : PlanesEmbedding m n) :
    embeddingEdge.{u} f = edge f.toHom :=
  rfl

theorem δ_one_embeddingEdge (f : PlanesEmbedding m n) :
    ((Disk2Op.{u} false false : SSet.{u + 1}).δ 1 (embeddingEdge f)).1 =
      OperadicNerve.vertex (planes.{u} m) :=
  OperadicNerve.δ_one_edge f.toHom

theorem δ_zero_embeddingEdge (f : PlanesEmbedding m n) :
    ((Disk2Op.{u} false false : SSet.{u + 1}).δ 0 (embeddingEdge f)).1 =
      OperadicNerve.vertex (planes.{u} n) :=
  OperadicNerve.δ_zero_edge f.toHom

/-- The edge of the identity embedding is the degenerate edge at the vertex of the planes. -/
theorem embeddingEdge_refl (n : ℕ) :
    (embeddingEdge.{u} (PlanesEmbedding.refl n)).1 =
      (OperadicNerve (Surface.forget.{u} false) (Surface.continuous_comp false)).σ 0
        (OperadicNerve.vertex (planes.{u} n)) :=
  (congrArg OperadicNerve.edge (PlanesEmbedding.toHom_refl n)).trans
    (OperadicNerve.σ_zero_vertex _).symm

theorem embeddingEdge_injective :
    Function.Injective (embeddingEdge.{u} : PlanesEmbedding m n → _) := fun _ _ h =>
  PlanesEmbedding.toHom_injective (OperadicNerve.edge_injective (congrArg Subtype.val h))

section Isotopy

variable (f : PlanesEmbedding l m) (g : PlanesEmbedding m n)
  (H : unitInterval → PlanesEmbedding l n) (hindex : ∀ t, (H t).index = g.index ∘ f.index)
  (hcont : ∀ i, Continuous fun q : unitInterval × EuclideanSpace ℝ (Fin 2) =>
    (H q.1).map i q.2)
  (hend : H 1 = f.comp g)

theorem δ_two_isotopySimplex :
    (Disk2Op.{u} false false : SSet.{u + 1}).δ 2 (isotopySimplex f g H hindex hcont hend) =
      embeddingEdge f :=
  Subtype.ext (OperadicNerve.δ_two_triangle _ _ _)

theorem δ_zero_isotopySimplex :
    (Disk2Op.{u} false false : SSet.{u + 1}).δ 0 (isotopySimplex f g H hindex hcont hend) =
      embeddingEdge g :=
  Subtype.ext (OperadicNerve.δ_zero_triangle _ _ _)

theorem δ_one_isotopySimplex :
    (Disk2Op.{u} false false : SSet.{u + 1}).δ 1 (isotopySimplex f g H hindex hcont hend) =
      embeddingEdge (H 0) :=
  Subtype.ext (OperadicNerve.δ_one_triangle _ _ _)

end Isotopy

/-- The edge of a path of morphisms of families determines the path. -/
theorem apply_of_pathEdge_eq {X Y : Fam (Surface.forget.{u} false) (Surface.continuous_comp false)}
    {a b a' b' : X ⟶ Y} {γ : Path a b} {γ' : Path a' b'}
    (h : Fam.pathEdge γ = Fam.pathEdge γ') (t : unitInterval) : γ t = γ' t := by
  have h' : (TopCat.pathEquiv (X := TopCat.of (X ⟶ Y)).symm γ).hom =
      (TopCat.pathEquiv (X := TopCat.of (X ⟶ Y)).symm γ').hom :=
    TopCat.toSSetObj₁Equiv.symm.injective h
  have h'' : γ (TopCat.I.homeomorph.{u} (TopCat.I.homeomorph.{u}.symm t)) =
      γ' (TopCat.I.homeomorph.{u} (TopCat.I.homeomorph.{u}.symm t)) :=
    congrArg (fun φ : TopCat.I ⟶ TopCat.of (X ⟶ Y) => φ (TopCat.I.homeomorph.symm t)) h'
  rwa [Homeomorph.apply_symm_apply] at h''

/-- Two isotopies with the same simplex are equal at every time. -/
theorem apply_of_isotopySimplex_eq (f : PlanesEmbedding l m) (g : PlanesEmbedding m n)
    {H H' : unitInterval → PlanesEmbedding l n} {hindex hindex' hcont hcont' hend hend'}
    (h : isotopySimplex.{u} f g H hindex hcont hend =
      isotopySimplex f g H' hindex' hcont' hend') (t : unitInterval) : H t = H' t :=
  PlanesEmbedding.toHom_injective (apply_of_pathEdge_eq
    (CoherentNerve.triangle_injective f.toHom g.toHom
      (Fam.δ_zero_pathEdge (isotopyPath f g H hindex hcont hend))
      (Fam.δ_zero_pathEdge (isotopyPath f g H' hindex' hcont' hend')) (congrArg Subtype.val h)) t)

/-- Whatever path the simplex of an isotopy comes from, at the time `t` that path is the
embedding `H t`: it sends the `i`-th plane by `(H t).map i` in coordinates. -/
theorem isotopySimplex_components (f : PlanesEmbedding l m) (g : PlanesEmbedding m n)
    {H : unitInterval → PlanesEmbedding l n} {hindex hcont hend}
    {F : planes.{u} l ⟶ planes.{u} n} (γ : Path F (f.toHom ≫ g.toHom))
    (h : (isotopySimplex f g H hindex hcont hend).1 = OperadicNerve.triangle f.toHom g.toHom γ)
    (t : unitInterval) (i : Fin l) :
    ∃ φ : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
      (γ t).1 i = Sum.inr ⟨(H t).index i, φ⟩ ∧
        ∀ p, ModelDisk.toPlane ((Surface.forget false).map φ (ModelDisk.ofPlane p)) =
          (H t).map i p := by
  have e : (H t).toHom = γ t := apply_of_pathEdge_eq
    (CoherentNerve.triangle_injective f.toHom g.toHom
      (Fam.δ_zero_pathEdge (isotopyPath f g H hindex hcont hend))
      (Fam.δ_zero_pathEdge γ) h) t
  exact e ▸ PlanesEmbedding.toHom_apply (H t) i

theorem δ_two_compositeSimplex (f : PlanesEmbedding l m) (g : PlanesEmbedding m n) :
    (Disk2Op.{u} false false : SSet.{u + 1}).δ 2 (compositeSimplex f g) = embeddingEdge f :=
  δ_two_isotopySimplex ..

theorem δ_zero_compositeSimplex (f : PlanesEmbedding l m) (g : PlanesEmbedding m n) :
    (Disk2Op.{u} false false : SSet.{u + 1}).δ 0 (compositeSimplex f g) = embeddingEdge g :=
  δ_zero_isotopySimplex ..

theorem δ_one_compositeSimplex (f : PlanesEmbedding l m) (g : PlanesEmbedding m n) :
    (Disk2Op.{u} false false : SSet.{u + 1}).δ 1 (compositeSimplex f g) =
      embeddingEdge (f.comp g) :=
  δ_one_isotopySimplex ..

section Homotopy

variable (H : unitInterval → PlanesEmbedding m n) (hindex : ∀ t, (H t).index = (H 1).index)
  (hcont : ∀ i, Continuous fun q : unitInterval × EuclideanSpace ℝ (Fin 2) =>
    (H q.1).map i q.2)

theorem δ_two_homotopySimplex :
    (Disk2Op.{u} false false : SSet.{u + 1}).δ 2 (homotopySimplex H hindex hcont) =
      embeddingEdge (H 1) :=
  δ_two_isotopySimplex ..

theorem δ_one_homotopySimplex :
    (Disk2Op.{u} false false : SSet.{u + 1}).δ 1 (homotopySimplex H hindex hcont) =
      embeddingEdge (H 0) :=
  δ_one_isotopySimplex ..

theorem δ_zero_homotopySimplex :
    (Disk2Op.{u} false false : SSet.{u + 1}).δ 0 (homotopySimplex H hindex hcont) =
      edge (𝟙 (planes.{u} n)) :=
  (δ_zero_isotopySimplex ..).trans (congrArg edge (PlanesEmbedding.toHom_refl n))

end Homotopy

/-! ### Examples -/

/-- Two planes as the left and the right open half of a plane. -/
def halves : PlanesEmbedding 2 1 where
  index _ := 0
  map i := PlaneMap.prod (![IncreasingMap.negExp, IncreasingMap.exp] i) IncreasingMap.id
  smooth _ := PlaneMap.contDiff_prod (IncreasingMap.contDiff _) IncreasingMap.id.contDiff
  injective _ := PlaneMap.injective_prod (IncreasingMap.injective _) IncreasingMap.id.injective
  positive i p := by
    rw [PlaneMap.det_fderiv_prod (IncreasingMap.differentiable _) IncreasingMap.id.differentiable]
    exact mul_pos (IncreasingMap.deriv_pos _ _) (IncreasingMap.id.deriv_pos _)
  apart i i' h _ p q e := by
    obtain ⟨rfl, rfl⟩ := fin_two_lt h
    exact ((IncreasingMap.negExp_neg (p 0)).trans (IncreasingMap.exp_pos (q 0))).ne
      (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e)

theorem halves_map_fst (p : EuclideanSpace ℝ (Fin 2)) :
    halves.map 0 p 0 < 0 ∧ 0 < halves.map 1 p 0 :=
  ⟨IncreasingMap.negExp_neg (p 0), IncreasingMap.exp_pos (p 0)⟩

/-- The plane mapped to itself by an increasing map of the first coordinate. -/
def stretch (a : IncreasingMap) : PlanesEmbedding 1 1 where
  index := id
  map _ := PlaneMap.prod a IncreasingMap.id
  smooth _ := PlaneMap.contDiff_prod a.contDiff IncreasingMap.id.contDiff
  injective _ := PlaneMap.injective_prod a.injective IncreasingMap.id.injective
  positive _ p := by
    rw [PlaneMap.det_fderiv_prod a.differentiable IncreasingMap.id.differentiable]
    exact mul_pos (a.deriv_pos _) (IncreasingMap.id.deriv_pos _)
  apart _ _ h hi := absurd hi h.ne

theorem exists_half_plane :
    ∃ f : PlanesEmbedding 1 1, f.map 0 = PlaneMap.prod IncreasingMap.exp IncreasingMap.id :=
  ⟨stretch IncreasingMap.exp, rfl⟩

/-- An embedding may be the identity on the left half of the plane and not on the right half, where
this one keeps the first coordinate below `2`: it is smooth, and not analytic. -/
theorem exists_squeeze :
    ∃ f : PlanesEmbedding 1 1, (∀ p, p 0 ≤ 0 → f.map 0 p = p) ∧ ∀ p, f.map 0 p 0 < 2 := by
  refine ⟨stretch IncreasingMap.squeeze, fun p hp => ?_, fun p => IncreasingMap.squeeze_lt (p 0)⟩
  ext i
  fin_cases i
  exacts [IncreasingMap.squeeze_of_nonpos hp, rfl]

theorem exists_halves :
    ∃ f : PlanesEmbedding 2 1, (∀ p, f.map 0 p 0 < 0) ∧ ∀ p, 0 < f.map 1 p 0 :=
  ⟨halves, fun p => (halves_map_fst p).1, fun p => (halves_map_fst p).2⟩

theorem exists_row (n : ℕ) : ∃ f : PlanesEmbedding n 1,
    ∀ (i : Fin n) p, ((i : ℕ) : ℝ) < f.map i p 0 ∧ f.map i p 0 < (i : ℕ) + 1 := by
  let a : Fin n → IncreasingMap := fun i =>
    (IncreasingMap.negExp.comp IncreasingMap.exp).comp (IncreasingMap.translate (i : ℕ))
  have ha : ∀ (i : Fin n) x, ((i : ℕ) : ℝ) < a i x ∧ a i x < (i : ℕ) + 1 := fun i x => by
    have h0 := Real.exp_pos (IncreasingMap.negExp x)
    have h1 : Real.exp (IncreasingMap.negExp x) < 1 :=
      Real.exp_lt_one_iff.2 (IncreasingMap.negExp_neg x)
    change ((i : ℕ) : ℝ) < Real.exp (IncreasingMap.negExp x) + (i : ℕ) ∧
      Real.exp (IncreasingMap.negExp x) + (i : ℕ) < (i : ℕ) + 1
    constructor <;> linarith
  refine ⟨{ index := fun _ => 0
            map := fun i => PlaneMap.prod (a i) IncreasingMap.id
            smooth := fun i => PlaneMap.contDiff_prod (a i).contDiff IncreasingMap.id.contDiff
            injective := fun i => PlaneMap.injective_prod (a i).injective
              IncreasingMap.id.injective
            positive := fun i p => by
              rw [PlaneMap.det_fderiv_prod (a i).differentiable IncreasingMap.id.differentiable]
              exact mul_pos ((a i).deriv_pos _) (IncreasingMap.id.deriv_pos _)
            apart := fun i i' h _ p q e => ?_ }, fun i p => ha i (p 0)⟩
  have e0 : a i (p 0) = a i' (q 0) := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e
  have hlt : ((i : ℕ) : ℝ) + 1 ≤ (i' : ℕ) := by exact_mod_cast Nat.succ_le_of_lt h
  linarith [(ha i (p 0)).2, (ha i' (q 0)).1]

theorem exists_juxtaposition {m' n' : ℕ} (f : PlanesEmbedding m n) (g : PlanesEmbedding m' n') :
    ∃ h : PlanesEmbedding (m + m') (n + n'),
      (∀ i, h.index (Fin.castAdd m' i) = Fin.castAdd n' (f.index i) ∧
        h.map (Fin.castAdd m' i) = f.map i) ∧
      ∀ j, h.index (Fin.natAdd m j) = Fin.natAdd n (g.index j) ∧
        h.map (Fin.natAdd m j) = g.map j := by
  let ι : Fin (m + m') → Fin (n + n') :=
    Fin.addCases (fun i => Fin.castAdd n' (f.index i)) fun j => Fin.natAdd n (g.index j)
  let M : Fin (m + m') → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    Fin.addCases f.map g.map
  refine ⟨{ index := ι, map := M, smooth := ?_, injective := ?_, positive := ?_, apart := ?_ },
    fun i => ⟨by simp [ι], by simp [M]⟩, fun j => ⟨by simp [ι], by simp [M]⟩⟩
  · refine fun i => Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simpa [M] using f.smooth a
    · simpa [M] using g.smooth b
  · refine fun i => Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simpa [M] using f.injective a
    · simpa [M] using g.injective b
  · refine fun i => Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simpa [M] using f.positive a
    · simpa [M] using g.positive b
  · refine fun i => Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
      refine fun i' => Fin.addCases (fun a' => ?_) (fun b' => ?_) i' <;>
      intro hlt hi p q e <;> simp only [M, ι, Fin.addCases_left, Fin.addCases_right] at hi e
    · exact f.apart a a' hlt (Fin.castAdd_injective _ _ hi) p q e
    · simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at hi
      omega
    · simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at hi
      omega
    · exact g.apart b b' (Fin.lt_def.2 (by
        rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at hlt
        omega))
        (Fin.natAdd_injective _ _ hi) p q e

/-- The rotations of the plane by the angles from `0` to `π`. -/
def halfTurn (t : unitInterval) : PlanesEmbedding 1 1 where
  index := id
  map _ := PlaneMap.rot (Real.pi * t)
  smooth _ := PlaneMap.contDiff_rot _
  injective _ := PlaneMap.injective_rot _
  positive _ p := by rw [PlaneMap.det_fderiv_rot]; exact one_pos
  apart _ _ h hi := absurd hi h.ne

theorem continuous_halfTurn (i : Fin 1) :
    Continuous fun q : unitInterval × EuclideanSpace ℝ (Fin 2) => (halfTurn q.1).map i q.2 :=
  Continuous.comp (g := fun q : ℝ × EuclideanSpace ℝ (Fin 2) => PlaneMap.rot q.1 q.2)
    (f := fun q : unitInterval × EuclideanSpace ℝ (Fin 2) => (Real.pi * (q.1 : ℝ), q.2))
    PlaneMap.continuous_rot ((continuous_const.mul
      (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)

theorem halfTurn_ne : halfTurn 0 ≠ halfTurn 1 := by
  intro h
  have h1 := congrArg (fun f : PlanesEmbedding 1 1 => f.map 0 !₂[(1 : ℝ), 0] 0) h
  revert h1
  change Real.cos (Real.pi * 0) * (1 : ℝ) - Real.sin (Real.pi * 0) * 0 =
    Real.cos (Real.pi * 1) * (1 : ℝ) - Real.sin (Real.pi * 1) * 0 → False
  rw [mul_zero, mul_one Real.pi, Real.cos_zero, Real.cos_pi]
  norm_num

/-- The half-turn is a 2-morphism other than the constant isotopy at its end. -/
theorem homotopySimplex_halfTurn_ne :
    homotopySimplex.{u} halfTurn (fun _ => rfl) continuous_halfTurn ≠
      compositeSimplex (halfTurn 1) (PlanesEmbedding.refl 1) := fun h =>
  halfTurn_ne ((apply_of_isotopySimplex_eq _ _ h 0).trans (PlanesEmbedding.comp_refl _))

/-- The two halves of the plane followed by the rotation by `π * t`. -/
def turningHalves (t : unitInterval) : PlanesEmbedding 2 1 :=
  halves.comp (halfTurn t)

theorem continuous_turningHalves (i : Fin 2) :
    Continuous fun q : unitInterval × EuclideanSpace ℝ (Fin 2) => (turningHalves q.1).map i q.2 :=
  Continuous.comp (g := fun q : unitInterval × EuclideanSpace ℝ (Fin 2) =>
      (halfTurn q.1).map (halves.index i) q.2)
    (f := fun q : unitInterval × EuclideanSpace ℝ (Fin 2) => (q.1, halves.map i q.2))
    (continuous_halfTurn _) (continuous_fst.prodMk
      ((halves.smooth i).continuous.comp continuous_snd))

theorem halfTurn_zero : halfTurn 0 = PlanesEmbedding.refl 1 := by
  refine PlanesEmbedding.ext' rfl (funext fun _ => ?_)
  change PlaneMap.rot (Real.pi * 0) = id
  rw [mul_zero, PlaneMap.rot_zero]

/-- Turning the two halves is a 2-morphism from the halves to the halves followed by the
rotation by `π`. -/
theorem δ_isotopySimplex_turningHalves :
    let σ := isotopySimplex.{u} halves (halfTurn 1) turningHalves (fun _ => rfl)
      continuous_turningHalves rfl
    (Disk2Op.{u} false false : SSet.{u + 1}).δ 2 σ = embeddingEdge halves ∧
      (Disk2Op.{u} false false : SSet.{u + 1}).δ 0 σ = embeddingEdge (halfTurn 1) ∧
        (Disk2Op.{u} false false : SSet.{u + 1}).δ 1 σ = embeddingEdge halves := by
  refine ⟨δ_two_isotopySimplex .., δ_zero_isotopySimplex ..,
    (δ_one_isotopySimplex ..).trans (congrArg embeddingEdge ?_)⟩
  rw [turningHalves, halfTurn_zero, PlanesEmbedding.comp_refl]

/-- The halves and the halves followed by the rotation by `π` are different edges. -/
theorem embeddingEdge_halves_halfTurn_ne :
    embeddingEdge.{u} (halves.comp (halfTurn 1)) ≠ embeddingEdge halves := by
  intro h
  have h1 := congrArg (fun f : PlanesEmbedding 2 1 => f.map 0 0 0) (embeddingEdge_injective h)
  change Real.cos (Real.pi * 1) * halves.map 0 0 0 - Real.sin (Real.pi * 1) * halves.map 0 0 1 =
    halves.map 0 0 0 at h1
  rw [mul_one, Real.cos_pi, Real.sin_pi] at h1
  linarith [(halves_map_fst 0).1]

/-! ### Non-examples -/

/-- The reflection `(x, y) ↦ (x, -y)` does not preserve the orientation. -/
theorem not_exists_reflection :
    ¬ ∃ f : PlanesEmbedding 1 1, f.map 0 = PlaneMap.prod id Neg.neg := by
  rintro ⟨f, hf⟩
  have h := f.positive 0 0
  rw [hf, PlaneMap.det_fderiv_reflection] at h
  norm_num at h

theorem not_exists_constant (c : EuclideanSpace ℝ (Fin 2)) :
    ¬ ∃ f : PlanesEmbedding 1 1, f.map 0 = fun _ => c := by
  rintro ⟨f, hf⟩
  have h : f.map 0 0 = f.map 0 !₂[(1 : ℝ), 0] := by rw [hf]
  exact zero_ne_one (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) (f.injective 0 h))

/-- Two planes that go to the same plane have disjoint images. -/
theorem not_exists_two_identities : ¬ ∃ f : PlanesEmbedding 2 1, f.map = fun _ => id := by
  rintro ⟨f, hf⟩
  exact f.apart 0 1 Fin.zero_lt_one (Subsingleton.elim _ _) 0 0 (by rw [hf])

/-- Planes that go to different planes may have the same coordinates. -/
theorem exists_two_identities : ∃ f : PlanesEmbedding 2 2, f.map = fun _ => id :=
  ⟨PlanesEmbedding.refl 2, rfl⟩

theorem isEmpty_planesEmbedding_zero (m : ℕ) : IsEmpty (PlanesEmbedding (m + 1) 0) :=
  ⟨fun f => (f.index 0).elim0⟩

end

end FactorizationHomology.Disk2Op
