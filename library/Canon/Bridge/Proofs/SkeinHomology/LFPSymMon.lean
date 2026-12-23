/-
The infinity-operad of locally finitely presentable linear categories is symmetric monoidal.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Products.PairValues
import Canon.Bridge.Proofs.FactorizationHomology.Products.Segal
import Canon.Bridge.Proofs.SkeinHomology.LFPDetect
import Canon.Bridge.Proofs.SkeinHomology.LFPHorns
import Canon.Lemmas.InfinityCat.Cylinder

/-!
# `LFPOp k` is symmetric monoidal over pointed finite sets

`LFPOp k` is the part of `PrOp k` that its edges cut out.  A morphism with universal coordinates
out of locally finitely presentable categories lies in it and detects compactness, so it is a
coCartesian edge there; and a family lies in it when all its members do, so the Segal
isomorphisms of `PrOp k` restrict.

## Main results

* `FactorizationHomology.Bridge.isCoCartesianEdge_LFPOp`: coCartesian edges of `PrOp k` that lie
  in `LFPOp k` are coCartesian there.
* `FactorizationHomology.Bridge.isSymmetricMonoidal_LFPOp`: the symmetric monoidal structure.
-/

universe w

open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory PrTensor PrTensor.PrOp.Fam InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable {k : Type w} [CommRing k]

/-- A triangle of `PrOp k` is three morphisms of families of which the long one is isomorphic to
the composite. -/
theorem exists_homs_of_two_simplex (t : (PrOp.{w} k) _⦋2⦌) :
    ∃ (X Y Z : PrOp.Fam.{w} k) (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z),
      (PrOp.{w} k).δ 2 t = PrOp.edge f ∧ (PrOp.{w} k).δ 0 t = PrOp.edge g ∧
        (PrOp.{w} k).δ 1 t = PrOp.edge h ∧
          Nonempty (Hom.functor f ⋙ Hom.functor g ≅ Hom.functor h) := by
  obtain ⟨X, Y, f, hf⟩ : ∃ (X Y : PrOp.Fam.{w} k) (f : X ⟶ Y),
      (PrOp.{w} k).δ 2 t = PrOp.edge f := ⟨_, _, PrOp.hom _, (PrOp.edge_hom _).symm⟩
  obtain ⟨Y', Z, g, hg⟩ : ∃ (X Y : PrOp.Fam.{w} k) (f : X ⟶ Y),
      (PrOp.{w} k).δ 0 t = PrOp.edge f := ⟨_, _, PrOp.hom _, (PrOp.edge_hom _).symm⟩
  obtain ⟨X', Z', h, hh⟩ : ∃ (X Y : PrOp.Fam.{w} k) (f : X ⟶ Y),
      (PrOp.{w} k).δ 1 t = PrOp.edge f := ⟨_, _, PrOp.hom _, (PrOp.edge_hom _).symm⟩
  have e₁ := SSet.δ_comp_δ_self_apply (S := PrOp.{w} k) (i := (1 : Fin 2)) t
  have e₀ := SSet.δ_comp_δ_self_apply (S := PrOp.{w} k) (i := (0 : Fin 2)) t
  have e₂ := SSet.δ_comp_δ_apply (S := PrOp.{w} k) (i := (0 : Fin 2)) (j := (1 : Fin 2))
    (Fin.zero_le _) t
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.castSucc_zero, Fin.castSucc_one,
    hf, hg, hh, PrOp.δ_one_edge, PrOp.δ_zero_edge] at e₁ e₀ e₂
  have e₁' := PrOp.vertex_injective e₁
  have e₀' := PrOp.vertex_injective e₀
  have e₂' := PrOp.vertex_injective e₂
  subst e₁' e₀' e₂'
  obtain ⟨-, ⟨e⟩⟩ := (PrOp.exists_two_simplex_iff_comp f g h).1 ⟨t, hf, hg, hh⟩
  exact ⟨_, _, _, f, g, h, hf, hg, hh, ⟨e.symm⟩⟩

/-- Simplices are in `LFPOp k` with their edges. -/
theorem mem_LFPOp_of_forall_edge {d : SimplexCategoryᵒᵖ} (s : (PrOp.{w} k).obj d)
    (h : ∀ e : ⦋1⦌ ⟶ d.unop, (PrOp.{w} k).map e.op s ∈ (LFPOp.{w} k).obj (op ⦋1⦌)) :
    s ∈ (LFPOp.{w} k).obj d :=
  (PrOp.mem_LFPOp_iff_forall_edge s).2 h

/-- The long edge of a triangle is in `LFPOp k` with the two others. -/
theorem mem_LFPOp_long_edge (t : (PrOp.{w} k) _⦋2⦌)
    (h₂ : (PrOp.{w} k).δ 2 t ∈ (LFPOp.{w} k).obj _)
    (h₀ : (PrOp.{w} k).δ 0 t ∈ (LFPOp.{w} k).obj _) :
    (PrOp.{w} k).δ 1 t ∈ (LFPOp.{w} k).obj _ :=
  (LFPOp.{w} k).map (SimplexCategory.δ 1).op ((PrOp.mem_LFPOp_two_iff t).2 ⟨h₂, h₀⟩)

/-- An edge after a coCartesian edge out of locally finitely presentable categories is in
`LFPOp k` with the long edge of the triangle. -/
theorem mem_LFPOp_of_long_edge (t : (PrOp.{w} k) _⦋2⦌)
    (ht : IsCoCartesianEdge (PrOp.proj k) ((PrOp.{w} k).δ 2 t))
    (h₁ : (PrOp.{w} k).δ 1 t ∈ (LFPOp.{w} k).obj _) :
    (PrOp.{w} k).δ 0 t ∈ (LFPOp.{w} k).obj _ := by
  obtain ⟨X, Y, Z, f, g, h, hf, hg, hh, ⟨e⟩⟩ := exists_homs_of_two_simplex t
  rw [hf] at ht
  rw [hh, PrOp.edge_mem_LFPOp_iff] at h₁
  rw [hg, PrOp.edge_mem_LFPOp_iff]
  have hU := isUniversalHom_of_isCoCartesianEdge f ht
  exact ⟨(hU.isCompact h₁.1).1, h₁.2.1, hU.isCompact_of_comp h₁.1 g e h₁.2.2⟩

/-- A coCartesian edge of `PrOp k` out of locally finitely presentable categories is in
`LFPOp k`. -/
theorem mem_LFPOp_of_isCoCartesianEdge (E : (PrOp.{w} k) _⦋1⦌)
    (hE : IsCoCartesianEdge (PrOp.proj k) E)
    (h : (PrOp.{w} k).δ 1 E ∈ (LFPOp.{w} k).obj _) : E ∈ (LFPOp.{w} k).obj _ := by
  obtain ⟨X, Y, f, rfl⟩ : ∃ (X Y : PrOp.Fam.{w} k) (f : X ⟶ Y), E = PrOp.edge f :=
    ⟨_, _, PrOp.hom _, (PrOp.edge_hom _).symm⟩
  rw [PrOp.δ_one_edge, PrOp.vertex_mem_LFPOp_iff] at h
  obtain ⟨hY, hf⟩ := (isUniversalHom_of_isCoCartesianEdge f hE).isCompact h
  exact (PrOp.edge_mem_LFPOp_iff f).2 ⟨h, hY, hf⟩

/-- **CoCartesian edges of `PrOp k` in `LFPOp k` are coCartesian there.** -/
theorem isCoCartesianEdge_LFPOp (e : (LFPOp.{w} k : SSet.{w + 2}) _⦋1⦌)
    (he : IsCoCartesianEdge (PrOp.proj k) e.1) :
    IsCoCartesianEdge ((LFPOp.{w} k).ι ≫ PrOp.proj k) e :=
  isCoCartesianEdge_ι_comp_of_detect _ mem_LFPOp_of_forall_edge _ e he fun t h₂ h₁ =>
    mem_LFPOp_of_long_edge t (h₂ ▸ he) h₁

variable (k) in
/-- The structure map of `LFPOp k` is an inner fibration. -/
theorem innerFibration_LFPOp_proj : SSet.InnerFibration ((LFPOp.{w} k).ι ≫ PrOp.proj k) := by
  have : SSet.InnerFibration (LFPOp.{w} k).ι :=
    innerFibration_ι_of_forall_edge _ mem_LFPOp_of_forall_edge mem_LFPOp_long_edge
  have : SSet.InnerFibration (PrOp.proj.{w} k) := PrOp.innerFibration_proj
  exact ⟨SSet.innerFibrations.comp_mem _ _ SSet.InnerFibration.mem SSet.InnerFibration.mem⟩

variable (k) in
/-- The structure map of `LFPOp k` is a coCartesian fibration. -/
theorem isCoCartesianFibration_LFPOp :
    IsCoCartesianFibration ((LFPOp.{w} k).ι ≫ PrOp.proj k) := by
  refine ⟨innerFibration_LFPOp_proj k, fun x f hf => ?_⟩
  obtain ⟨e, he₁, hef, he⟩ := (isCoCartesianFibration_proj k).2 x.1 f hf
  exact ⟨⟨e, mem_LFPOp_of_isCoCartesianEdge e he (he₁ ▸ x.2)⟩, Subtype.ext he₁, hef,
    isCoCartesianEdge_LFPOp _ he⟩

section Cylinder

variable {L : SSet.{w + 2}} (h : L ⊗ Δ[1] ⟶ PrOp.{w} k)

/-- The component of a cylinder at a vertex. -/
abbrev cylinderEdge (a : L _⦋0⦌) : (PrOp.{w} k) _⦋1⦌ :=
  h.app _ ((L.σ 0 a, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{w + 2}))) : (L ⊗ Δ[1]) _⦋1⦌)

/-- The two triangles of the square of an edge in a cylinder. -/
theorem exists_cylinder_triangles (x : L _⦋1⦌) :
    ∃ t₀ t₁ : (PrOp.{w} k) _⦋2⦌,
      (PrOp.{w} k).δ 2 t₀ = cylinderEdge h (L.δ 1 x) ∧
        (PrOp.{w} k).δ 0 t₀ = (SSet.ι₁ ≫ h).app _ x ∧
        (PrOp.{w} k).δ 2 t₁ = (SSet.ι₀ ≫ h).app _ x ∧
        (PrOp.{w} k).δ 0 t₁ = cylinderEdge h (L.δ 0 x) ∧
        (PrOp.{w} k).δ 1 t₀ = (PrOp.{w} k).δ 1 t₁ ∧
        (PrOp.{w} k).δ 1 t₁ = h.app _
          ((x, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{w + 2}))) : (L ⊗ Δ[1]) _⦋1⦌) := by
  let u : (Δ[1] : SSet.{w + 2}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 _)
  let t₀ : (L ⊗ Δ[1]) _⦋2⦌ := (L.σ 0 x, (Δ[1] : SSet.{w + 2}).σ 1 u)
  let t₁ : (L ⊗ Δ[1]) _⦋2⦌ := (L.σ 1 x, (Δ[1] : SSet.{w + 2}).σ 0 u)
  refine ⟨h.app _ t₀, h.app _ t₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals refine (SSet.δ_naturality_apply h _ _).symm.trans ?_
  · exact congrArg (h.app _) (Prod.ext (SSet.δ_comp_σ_of_gt_apply (S := L) (i := 1) (j := 0)
      (by decide) x) (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
  · exact congrArg (h.app _) (Prod.ext (SSet.δ_comp_σ_self_apply (S := L) 0 x)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
  · exact congrArg (h.app _) (Prod.ext (SSet.δ_comp_σ_succ_apply (S := L) 1 x)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
  · exact congrArg (h.app _) (Prod.ext (SSet.δ_comp_σ_of_le_apply (S := L) (i := 0) (j := 0)
      (le_refl _) x) (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
  · refine Eq.trans ?_ (SSet.δ_naturality_apply h _ _)
    refine congrArg (h.app _) (Prod.ext ?_
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
    exact (SSet.δ_comp_σ_succ_apply (S := L) 0 x).trans
      (SSet.δ_comp_σ_self_apply (S := L) 1 x).symm
  · exact congrArg (h.app _) (Prod.ext (SSet.δ_comp_σ_self_apply (S := L) 1 x)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))

theorem yonedaEquiv_lift_comp_eq_cylinderEdge (a : L _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ h) = cylinderEdge h a := by
  refine congrArg (fun u => h.app _ u) (Prod.ext ?_ rfl)
  change (SSet.const a : Δ[1] ⟶ L).app _ _ = L.σ 0 a
  simp [SSet.const]
  exact congrArg (fun g => L.map (Quiver.Hom.op g) a) (Subsingleton.elim _ _)

/-- The component of a cylinder starts at its vertex. -/
theorem δ_one_cylinderEdge (a : L _⦋0⦌) :
    (PrOp.{w} k).δ 1 (cylinderEdge h a) = (SSet.ι₀ ≫ h).app _ a := by
  rw [← yonedaEquiv_lift_comp_eq_cylinderEdge]
  exact δ_one_component h a

/-- The component of a cylinder ends at the image of its vertex. -/
theorem δ_zero_cylinderEdge (a : L _⦋0⦌) :
    (PrOp.{w} k).δ 0 (cylinderEdge h a) = (SSet.ι₁ ≫ h).app _ a := by
  rw [← yonedaEquiv_lift_comp_eq_cylinderEdge]
  exact δ_zero_component h a

variable {S : SSet.{w + 2}} {p : PrOp.{w} k ⟶ S} {f : S _⦋1⦌}

/-- The components of a coCartesian transformation are coCartesian. -/
theorem isCoCartesianEdge_cylinderEdge (hh : IsCoCartesianTransformation p f h) (a : L _⦋0⦌) :
    IsCoCartesianEdge p (cylinderEdge h a) :=
  yonedaEquiv_lift_comp_eq_cylinderEdge h a ▸ hh.2 a

/-- A cylinder that is a coCartesian transformation lies in `LFPOp k` once its start does. -/
theorem cylinder_mem_LFPOp {f₀ : NFin.{w + 2} _⦋1⦌}
    (hh : IsCoCartesianTransformation (PrOp.proj k) f₀ h)
    (h₀ : ∀ d (x : L.obj d), (SSet.ι₀ ≫ h).app d x ∈ (LFPOp.{w} k).obj d) :
    SSet.Subcomplex.range h ≤ LFPOp.{w} k := by
  have hcomp : ∀ a, cylinderEdge h a ∈ (LFPOp.{w} k).obj _ := fun a =>
    mem_LFPOp_of_isCoCartesianEdge _ (isCoCartesianEdge_cylinderEdge h hh a)
      (δ_one_cylinderEdge h a ▸ h₀ _ a)
  rintro d _ ⟨y, rfl⟩
  refine mem_LFPOp_of_forall_edge _ fun e => ?_
  rw [← NatTrans.naturality_apply]
  generalize (L ⊗ Δ[1] : SSet.{w + 2}).map e.op y = z
  obtain ⟨x, r⟩ := z
  obtain ⟨t₀, t₁, h₂₀, h₀₀, h₂₁, h₀₁, h₁₁, hid⟩ := exists_cylinder_triangles h x
  have hlong : (PrOp.{w} k).δ 1 t₁ ∈ (LFPOp.{w} k).obj _ :=
    mem_LFPOp_long_edge t₁ (h₂₁ ▸ h₀ _ x) (h₀₁ ▸ hcomp _)
  have hle : r 0 ≤ r 1 := SSet.stdSimplex.monotone_apply r (by decide)
  have key : ∀ a b : Fin 2, a ≤ b → (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 1) := by
    decide
  rcases key _ _ hle with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · have := h₀ _ x
    convert this using 1
    exact congrArg (h.app _) (Prod.ext rfl
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> assumption))
  · have := mem_LFPOp_of_long_edge t₀ (h₂₀ ▸ isCoCartesianEdge_cylinderEdge h hh _) (h₁₁ ▸ hlong)
    rw [h₀₀] at this
    convert this using 1
    exact congrArg (h.app _) (Prod.ext rfl
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> assumption))
  · convert hlong using 1
    refine Eq.trans ?_ hid.symm
    exact congrArg (h.app _) (Prod.ext rfl
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> assumption))

end Cylinder

section Members

variable {n : ℕ}

/-- An edge over `ρ^i` that is coCartesian is a morphism with universal coordinates which keeps
the `i`-th member. -/
theorem exists_keep_eq {i : Fin n} (E : (PrOp.{w} k) _⦋1⦌)
    (hE : IsCoCartesianEdge (PrOp.proj k) E)
    (hp : (PrOp.proj k).app _ E = (NFin.rho.{w + 2} n i).edge) :
    ∃ (V : Fin n → Pr.{w, w, w+1} k) (P : Pr.{w, w, w+1} k)
      (u : PrOp.Fam.of V ⟶ PrOp.Fam.single P),
      E = PrOp.edge u ∧ IsUniversalHom u ∧ ∀ l, Hom.index u l ≠ none ↔ l = i := by
  obtain ⟨X, Y, u, rfl⟩ : ∃ (X Y : PrOp.Fam.{w} k) (f : X ⟶ Y), E = PrOp.edge f :=
    ⟨_, _, PrOp.hom _, (PrOp.edge_hom _).symm⟩
  rw [PrOp.proj_app_edge] at hp
  obtain ⟨e₀, e₁, e₂⟩ := (InfinityCat.mk₁_eq_mk₁_iff _ _).1 hp
  obtain ⟨m, V⟩ := X
  obtain ⟨m', W⟩ := Y
  obtain rfl : m = n := congrArg FinPtd.card e₀
  obtain rfl : m' = 1 := congrArg FinPtd.card e₁
  obtain ⟨P, rfl⟩ : ∃ P, W = fun _ => P :=
    ⟨W 0, funext fun l => congrArg W (Subsingleton.elim _ _)⟩
  refine ⟨V, P, u, rfl, isUniversalHom_of_isCoCartesianEdge u hE, fun l => ?_⟩
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e₂
  change (Hom.index u l ≠ none ↔ l = i)
  rw [show Hom.index u l = FinPtd.rho.{w + 2} m i l from congrFun e₂ l]
  by_cases hl : l = i <;> simp [FinPtd.rho, hl]

/-- A family with `n` members lies in `LFPOp k` when edges that keep its members end there. -/
theorem vertex_mem_LFPOp_of_keeps (v : (PrOp.{w} k) _⦋0⦌)
    (hv : (PrOp.proj k).app _ v = NFin.pt n)
    (h : ∀ i : Fin n, ∃ E : (PrOp.{w} k) _⦋1⦌, (PrOp.{w} k).δ 1 E = v ∧
      IsCoCartesianEdge (PrOp.proj k) E ∧ (PrOp.proj k).app _ E = (NFin.rho.{w + 2} n i).edge ∧
        (PrOp.{w} k).δ 0 E ∈ (LFPOp.{w} k).obj _) :
    v ∈ (LFPOp.{w} k).obj _ := by
  obtain ⟨X, rfl⟩ : ∃ X : PrOp.Fam.{w} k, v = PrOp.vertex X := ⟨_, (PrOp.vertex_family _).symm⟩
  rw [PrOp.proj_app_vertex] at hv
  have hn : X.1 = n := congrArg (fun y : ComposableArrows FinPtd.{w + 2} 0 => (y.obj 0).card) hv
  rw [PrOp.vertex_mem_LFPOp_iff]
  intro l
  obtain ⟨E, h₁, hE, hp, h₀⟩ := h (Fin.cast hn l)
  obtain ⟨V, P, u, rfl, hU, hidx⟩ := exists_keep_eq E hE hp
  rw [PrOp.δ_one_edge] at h₁
  obtain rfl := PrOp.vertex_injective h₁
  obtain ⟨F, hF, -, -⟩ := hU.exists_comp_oneEval rfl (Fin.cast hn l) hidx
  rw [PrOp.δ_zero_edge] at h₀
  have := (PrOp.pt_mem_LFPOp_iff P).1 h₀
  exact F.asEquivalence.symm.isCardinalLocallyPresentable Cardinal.aleph0.{w}

/-- An edge into a family with `n` members lies in `LFPOp k` when its composites with edges that
keep its members do. -/
theorem edge_mem_LFPOp_of_keeps (E : (PrOp.{w} k) _⦋1⦌)
    (hn : (PrOp.proj k).app _ ((PrOp.{w} k).δ 0 E) = NFin.pt n)
    (hsrc : (PrOp.{w} k).δ 1 E ∈ (LFPOp.{w} k).obj _)
    (h : ∀ i : Fin n, ∃ t : (PrOp.{w} k) _⦋2⦌, (PrOp.{w} k).δ 2 t = E ∧
      IsCoCartesianEdge (PrOp.proj k) ((PrOp.{w} k).δ 0 t) ∧
        (PrOp.proj k).app _ ((PrOp.{w} k).δ 0 t) = (NFin.rho.{w + 2} n i).edge ∧
          (PrOp.{w} k).δ 1 t ∈ (LFPOp.{w} k).obj _) :
    E ∈ (LFPOp.{w} k).obj _ := by
  have htgt : (PrOp.{w} k).δ 0 E ∈ (LFPOp.{w} k).obj _ :=
    vertex_mem_LFPOp_of_keeps _ hn fun i => by
      obtain ⟨t, h₂, hu, hp, h₁⟩ := h i
      refine ⟨(PrOp.{w} k).δ 0 t, ?_, hu, hp, ?_⟩
      · obtain ⟨X, Y, Z, f, g, r, hf, hg, -⟩ := exists_homs_of_two_simplex t
        rw [← h₂, hf, hg, PrOp.δ_one_edge, PrOp.δ_zero_edge]
      · obtain ⟨X, Y, Z, f, g, r, -, hg, hr, -⟩ := exists_homs_of_two_simplex t
        rw [hg, PrOp.δ_zero_edge, ← PrOp.δ_zero_edge r, ← hr]
        exact (LFPOp.{w} k).map (SimplexCategory.δ 0).op h₁
  obtain ⟨X, Y, f, rfl⟩ : ∃ (X Y : PrOp.Fam.{w} k) (f : X ⟶ Y), E = PrOp.edge f :=
    ⟨_, _, PrOp.hom _, (PrOp.edge_hom _).symm⟩
  rw [PrOp.δ_one_edge, PrOp.vertex_mem_LFPOp_iff] at hsrc
  rw [PrOp.δ_zero_edge] at htgt hn
  rw [PrOp.edge_mem_LFPOp_iff]
  refine ⟨hsrc, (PrOp.vertex_mem_LFPOp_iff Y).1 htgt, fun x hx l => ?_⟩
  have hY : Y.1 = n := by
    rw [PrOp.proj_app_vertex] at hn
    exact congrArg (fun y : ComposableArrows FinPtd.{w + 2} 0 => (y.obj 0).card) hn
  obtain ⟨t, h₂, hu, hp, h₁⟩ := h (Fin.cast hY l)
  obtain ⟨X₁, Y₁, Z₁, f₁, g₁, h₃, hf₁, hg₁, hh₁, ⟨e₁⟩⟩ := exists_homs_of_two_simplex t
  obtain ⟨V, P, u, hu', hU, hidx⟩ := exists_keep_eq _ hu hp
  have hf₁' : PrOp.edge f₁ = PrOp.edge f := hf₁.symm.trans h₂
  have hg₁' : PrOp.edge g₁ = PrOp.edge u := hg₁.symm.trans hu'
  rw [hh₁, PrOp.edge_mem_LFPOp_iff] at h₁
  have hvX := PrOp.vertex_injective ((PrOp.δ_one_edge f₁).symm.trans
    ((congrArg ((PrOp.{w} k).δ 1) hf₁').trans (PrOp.δ_one_edge f)))
  have hvY := PrOp.vertex_injective ((PrOp.δ_zero_edge f₁).symm.trans
    ((congrArg ((PrOp.{w} k).δ 0) hf₁').trans (PrOp.δ_zero_edge f)))
  have hvY' := PrOp.vertex_injective ((PrOp.δ_one_edge g₁).symm.trans
    ((congrArg ((PrOp.{w} k).δ 1) hg₁').trans (PrOp.δ_one_edge u)))
  have hvZ := PrOp.vertex_injective ((PrOp.δ_zero_edge g₁).symm.trans
    ((congrArg ((PrOp.{w} k).δ 0) hg₁').trans (PrOp.δ_zero_edge u)))
  subst hvX hvY hvY' hvZ
  obtain rfl := PrOp.edge_injective hf₁'
  obtain rfl := PrOp.edge_injective hg₁'
  obtain ⟨F, hF, -, hFeq⟩ := hU.exists_comp_oneEval rfl (Fin.cast hY l) hidx
  have hc : IsFinitelyPresentable.{w} (F.obj ((Hom.functor f₁).obj x (Fin.cast hY l))) := by
    have := (isCardinalPresentable _ Cardinal.aleph0.{w}).prop_of_iso
      (Pi.isoApp (e₁.app x) (0 : Fin 1)).symm (h₁.2.2 x hx 0)
    exact (congrArg (fun y => IsFinitelyPresentable.{w} y)
      (Functor.congr_obj hFeq ((Hom.functor f₁).obj x))).mp this
  have : IsCardinalPresentable (F.asEquivalence.functor.obj ((Hom.functor f₁).obj x l))
      Cardinal.aleph0.{w} := hc
  exact (isCardinalPresentable _ Cardinal.aleph0.{w}).prop_of_iso
    (F.asEquivalence.unitIso.app _).symm
    (F.asEquivalence.symm.toAdjunction.isCardinalPresentable_leftAdjoint_obj
      Cardinal.aleph0.{w} _)

/-- A family lies in `LFPOp k` when its members do, and so does a simplex of families. -/
theorem mem_LFPOp_of_members
    {F : Fin n → ((fibre (PrOp.proj.{w} k) (NFin.pt n) : SSet.{w + 2}) ⟶
      fibre (PrOp.proj k) (NFin.pt 1))}
    (hF : ∀ i, IsAssociatedFunctor (PrOp.proj k) (NFin.rho n i) (F i)) {d : SimplexCategoryᵒᵖ}
    (x : (fibre (PrOp.proj.{w} k) (NFin.pt n) : SSet.{w + 2}).obj d)
    (hx : ∀ i, ((F i).app d x).1 ∈ (LFPOp.{w} k).obj d) : x.1 ∈ (LFPOp.{w} k).obj d := by
  choose h hh h₀ h₁ using hF
  let K : SSet.{w + 2} := fibre (PrOp.proj.{w} k) (NFin.pt n)
  have hover : ∀ (i : Fin n) (a : K _⦋0⦌),
      (PrOp.proj k).app _ (cylinderEdge (h i) a) = (NFin.rho.{w + 2} n i).edge := fun i a => by
    refine (congrArg (fun φ : _ ⟶ NFin.{w + 2} => φ.app _
      ((K.σ 0 a, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{w + 2}))))) (hh i).1).trans ?_
    change (SSet.yonedaEquiv.symm (NFin.rho.{w + 2} n i).edge).app _
      (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{w + 2}))) = _
    exact SSet.yonedaEquiv_symm_app_id _
  have hvertex : ∀ a : K _⦋0⦌,
      (∀ i, ((F i).app _ a).1 ∈ (LFPOp.{w} k).obj _) → a.1 ∈ (LFPOp.{w} k).obj _ := fun a ha =>
    vertex_mem_LFPOp_of_keeps a.1 ((vertex_mem_fibre_iff (PrOp.proj.{w} k) _ a.1).1 a.2)
      fun i => ⟨cylinderEdge (h i) a, (δ_one_cylinderEdge _ a).trans (by rw [h₀]; rfl),
        isCoCartesianEdge_cylinderEdge _ (hh i) a, hover i a,
        by rw [δ_zero_cylinderEdge, h₁]; exact ha i⟩
  refine mem_LFPOp_of_forall_edge _ fun e => ?_
  have hxe : ∀ i, ((F i).app _ (K.map e.op x)).1 ∈ (LFPOp.{w} k).obj _ := fun i => by
    rw [NatTrans.naturality_apply]
    exact (LFPOp.{w} k).map e.op (hx i)
  change (K.map e.op x).1 ∈ _
  generalize K.map e.op x = z at hxe
  have hz : ∀ j, (K.δ j z).1 ∈ (LFPOp.{w} k).obj _ := fun j => hvertex _ fun i => by
    rw [SSet.δ_naturality_apply]
    exact (LFPOp.{w} k).map (SimplexCategory.δ j).op (hxe i)
  refine edge_mem_LFPOp_of_keeps z.1
    ((vertex_mem_fibre_iff (PrOp.proj.{w} k) _ (K.δ 0 z).1).1 (K.δ 0 z).2) (hz 1) fun i => ?_
  obtain ⟨t₀, t₁, h₂₀, h₀₀, h₂₁, h₀₁, h₁₁, -⟩ := exists_cylinder_triangles (h i) z
  refine ⟨t₁, h₂₁.trans (by rw [h₀]; rfl), h₀₁ ▸ isCoCartesianEdge_cylinderEdge _ (hh i) _,
    (congrArg ((PrOp.proj k).app _) h₀₁).trans (hover i _), ?_⟩
  rw [← h₁₁]
  refine mem_LFPOp_long_edge t₀ ?_ ?_
  · rw [h₂₀]
    refine mem_LFPOp_of_isCoCartesianEdge _ (isCoCartesianEdge_cylinderEdge (h i) (hh i) _) ?_
    rw [δ_one_cylinderEdge, h₀]
    exact hz 1
  · rw [h₀₀, h₁]
    exact hxe i

end Members

/-- Simplices of a product are the families of simplices of the factors. -/
theorem bijective_of_isIso_pi_lift {I : Type} {K : SSet.{w + 2}} (L : I → SSet.{w + 2})
    [HasProduct L] (F : ∀ i, K ⟶ L i) [IsIso (Pi.lift F)] (d : SimplexCategoryᵒᵖ) :
    Function.Bijective fun (x : K.obj d) i => (F i).app d x := by
  have hπ : ∀ i x, (Pi.π L i).app d ((Pi.lift F).app d x) = (F i).app d x := fun i x =>
    congrArg (fun φ => φ.app d x) (Pi.lift_π F i)
  have hb := (isIso_iff_bijective ((Pi.lift F).app d)).1 inferInstance
  refine ⟨fun x y h => hb.1 (pi_obj_ext _ _ _ fun i => ?_), fun z => ?_⟩
  · rw [hπ, hπ]
    exact congrFun h i
  · induction d using Opposite.rec with | _ d => ?_
    obtain ⟨x, hx⟩ := hb.2 (SSet.yonedaEquiv
      (Pi.lift fun i => SSet.yonedaEquiv.symm (z i) : SSet.stdSimplex.obj d ⟶ ∏ᶜ L))
    refine ⟨x, funext fun i => (hπ i x).symm.trans ?_⟩
    rw [hx]
    exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (Pi.lift_π _ i)).trans (Equiv.apply_symm_apply _ _))

variable (k) in
/-- **The Segal condition for `LFPOp k`.** -/
theorem segal_LFPOp (n : ℕ) :
    ∃ F : Fin n → ((fibre ((LFPOp.{w} k).ι ≫ PrOp.proj k) (NFin.pt n) : SSet.{w + 2}) ⟶
        fibre ((LFPOp.{w} k).ι ≫ PrOp.proj k) (NFin.pt 1)),
      (∀ i, IsAssociatedFunctor ((LFPOp.{w} k).ι ≫ PrOp.proj k) (NFin.rho n i) (F i)) ∧
        IsEquivalence (Pi.lift F) := by
  obtain ⟨F, hF, hiso⟩ := exists_segal_isIso k n
  have hF' := hF
  choose h hh h₀ h₁ using hF'
  let q := (LFPOp.{w} k).ι ≫ PrOp.proj k
  let j : (fibre q (NFin.pt n) : SSet.{w + 2}) ⟶ fibre (PrOp.proj k) (NFin.pt n) :=
    SSet.Subcomplex.lift ((fibre q (NFin.pt n)).ι ≫ (LFPOp.{w} k).ι)
      (range_le_fibre _ _ _ (by rw [Category.assoc]; exact fibre_ι_comp _ _))
  have hcyl : ∀ i, SSet.ι₀ ≫ j ▷ Δ[1] ≫ h i = (fibre q (NFin.pt n)).ι ≫ (LFPOp.{w} k).ι :=
    fun i => by rw [SSet.ι₀_comp_assoc, h₀]; rfl
  have hh' : ∀ i, IsCoCartesianTransformation (PrOp.proj k) (NFin.rho.{w + 2} n i).edge
      (j ▷ Δ[1] ≫ h i) := fun i =>
    ⟨by rw [Category.assoc, (hh i).1, whiskerRight_snd_assoc], fun a => by
      have := (hh i).2 (j.app _ a)
      convert this using 2
      rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]⟩
  let H : ∀ i, (fibre q (NFin.pt n) : SSet.{w + 2}) ⊗ Δ[1] ⟶ (LFPOp.{w} k : SSet.{w + 2}) :=
    fun i => SSet.Subcomplex.lift (j ▷ Δ[1] ≫ h i) (cylinder_mem_LFPOp _ (hh' i) fun d x => by
      rw [hcyl]
      exact x.1.2)
  have hHq : ∀ i, H i ≫ q = snd _ Δ[1] ≫ SSet.yonedaEquiv.symm (NFin.rho.{w + 2} n i).edge :=
    fun i => (Category.assoc _ _ _).symm.trans (hh' i).1
  let G : Fin n → ((fibre q (NFin.pt n) : SSet.{w + 2}) ⟶ fibre q (NFin.pt 1)) := fun i =>
    SSet.Subcomplex.lift (SSet.ι₁ ≫ H i) (range_le_fibre _ _ _ (by
      rw [Category.assoc, hHq, ι₁_snd_yonedaEquiv_symm]
      exact congrArg SSet.const (NFin.rho.{w + 2} n i).tgt_eq))
  have hG : ∀ i d x, ((G i).app d x).1.1 = ((F i).app d (j.app d x)).1 := fun i d x =>
    congrArg (fun φ : (fibre (PrOp.proj.{w} k) (NFin.pt n) : SSet.{w + 2}) ⟶ PrOp.{w} k =>
      φ.app d (j.app d x)) (h₁ i)
  refine ⟨G, fun i => ⟨H i, ⟨hHq i, fun a =>
    isCoCartesianEdge_LFPOp _ ((hh' i).2 a)⟩, ?_, rfl⟩, ?_⟩
  · rw [← cancel_mono (LFPOp.{w} k).ι, Category.assoc]
    exact hcyl i
  have := innerFibration_LFPOp_proj k
  have : IsIso (Pi.lift G) := by
    refine isIso_pi_lift_of_bijective _ G (fun d x y hxy => ?_) fun d z => ?_
    · have e : j.app d x = j.app d y :=
        (bijective_of_isIso_pi_lift _ F d).1 (funext fun i => Subtype.ext
          ((hG i d x).symm.trans ((congrArg (fun w => w.1.1) (hxy i)).trans (hG i d y))))
      exact Subtype.ext (Subtype.ext (congrArg (fun v => v.1) e))
    · obtain ⟨x, hx⟩ := (bijective_of_isIso_pi_lift _ F d).2 fun i => ⟨(z i).1.1, (z i).2⟩
      have hmem : x.1 ∈ (LFPOp.{w} k).obj d := mem_LFPOp_of_members hF x fun i => by
        have e : (F i).app d x = ⟨(z i).1.1, (z i).2⟩ := congrFun hx i
        rw [e]
        exact (z i).1.2
      exact ⟨⟨⟨x.1, hmem⟩, x.2⟩, fun i => Subtype.ext (Subtype.ext
        ((hG i d ⟨⟨x.1, hmem⟩, x.2⟩).trans (congrArg Subtype.val (congrFun hx i))))⟩
  exact isEquivalence_of_isIso _

variable (k) in
/-- **`LFPOp k` is a symmetric monoidal infinity-category over pointed finite sets.** -/
theorem isSymmetricMonoidal_LFPOp :
    IsSymmetricMonoidal ((LFPOp.{w} k).ι ≫ PrOp.proj k) :=
  ⟨isCoCartesianFibration_LFPOp k, segal_LFPOp k⟩

end FactorizationHomology.Bridge
