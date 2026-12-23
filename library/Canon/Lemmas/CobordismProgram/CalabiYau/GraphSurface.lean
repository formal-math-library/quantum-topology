import Canon.Lemmas.Bordism.Higher.LevelSurface

/-!
# Surfaces that are graphs over a plane

A smooth map `g` of `ℝ^2` to itself has as its graph a surface in `ℝ^2 × ℝ^2`.  Its part over a
box is a bordism embedded in `ℝ^2 × ℝ^2` when it is bounded and the cuts are transversal, and a
frame of a fibre of a bundle, read in the coordinates of the plane, is a structure on it.

## Main definitions

* `CobordismProgram.IsCutGraph I g`: the conditions on `g`.
* `CobordismProgram.StrSimplex.graphSurface`: the surface with a constant structure.
-/

open CategoryTheory Bundle HigherBord

open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram

variable {k : Fin 2 → ℕ} {I : ∀ i : Fin 2, IntSimplex (k i) 0}
  {g : (Fin 2 → ℝ) → (Fin 2 → ℝ)}

/-- The graph of `g` over the box spanned by the intervals `I`. -/
def graphSurface (I : ∀ i : Fin 2, IntSimplex (k i) 0) (g : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    Set (Total 2 2 0) :=
  {x | x.2.1 = g x.1 ∧ x.2 ∈ boxFamily I}

/-- The graph of `g` in the box of `I` is a bordism: `g` is smooth, the graph is bounded and over
the intervals in the direction `i` every vector of box coordinates from `i` on is the shadow of a
tangent vector. -/
def IsCutGraph (I : ∀ i : Fin 2, IntSimplex (k i) 0) (g : (Fin 2 → ℝ) → (Fin 2 → ℝ)) : Prop :=
  ContDiff ℝ ∞ g ∧ (∀ x ∈ graphSurface I g, ‖x.1‖ ≤ 2) ∧
    ∀ i j, ∀ x ∈ graphSurface I g, (I i).a j x.2.2 ≤ x.2.1 i → x.2.1 i ≤ (I i).b j x.2.2 →
      ∀ w : Fin 2 → ℝ, ∃ u, ∀ m, i ≤ m → fderiv ℝ g x.1 u m = w m

/-- The three equations of the graph in the ambient vector space. -/
def graphEquation (g : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (e : Ambient 2 2 0) : Fin 3 → ℝ :=
  ![e.2.1 0 - g e.1 0, e.2.1 1 - g e.1 1, e.2.2 0 - 1]

/-- The derivative of the equations of the graph. -/
theorem fderiv_graphEquation (hg : ContDiff ℝ ∞ g) (x e : Ambient 2 2 0) :
    fderiv ℝ (graphEquation g) x e =
      ![e.2.1 0 - fderiv ℝ g x.1 e.1 0, e.2.1 1 - fderiv ℝ g x.1 e.1 1, e.2.2 0] := by
  have hd : ContDiff ℝ ∞ (graphEquation g) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact (contDiff_apply ℝ ℝ (0 : Fin 2)).comp contDiff_snd.fst |>.sub
        ((contDiff_apply ℝ ℝ (0 : Fin 2)).comp (hg.comp contDiff_fst))
    · exact (contDiff_apply ℝ ℝ (1 : Fin 2)).comp contDiff_snd.fst |>.sub
        ((contDiff_apply ℝ ℝ (1 : Fin 2)).comp (hg.comp contDiff_fst))
    · show ContDiff ℝ ∞ fun e : Ambient 2 2 0 => e.2.2 0 - 1
      fun_prop
  refine fderiv_apply_eq_of_forall_hasDerivAt_line (hd.differentiable (by simp) x) fun i => ?_
  have h1 : HasFDerivAt g (fderiv ℝ g x.1) x.1 := ((hg.differentiable (by simp)) _).hasFDerivAt
  have h2 := hasDerivAt_pi.1 (h1.hasLineDerivAt e.1)
  have hl : ∀ a b : ℝ, HasDerivAt (fun s : ℝ => a + s * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  fin_cases i
  · exact (hl (x.2.1 0) (e.2.1 0)).sub (h2 0)
  · exact (hl (x.2.1 1) (e.2.1 1)).sub (h2 1)
  · exact (hl (x.2.2 0) (e.2.2 0)).sub_const 1

/-- The three equations are a local equation of the graph at each of its points. -/
theorem IsCutGraph.isLocalEquation (h : IsCutGraph I g) {x : Total 2 2 0}
    (hx : x ∈ graphSurface I g) :
    IsLocalEquation (Total.toAmbient '' graphSurface I g) x.toAmbient (graphEquation g) := by
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box 2 I
  refine ⟨?_, ?_, W, hWo, (hW x).2 hx.2, ?_⟩
  · rw [contDiff_pi]
    intro i
    fin_cases i
    · exact (contDiff_apply ℝ ℝ (0 : Fin 2)).comp contDiff_snd.fst |>.sub
        ((contDiff_apply ℝ ℝ (0 : Fin 2)).comp (h.1.comp contDiff_fst))
    · exact (contDiff_apply ℝ ℝ (1 : Fin 2)).comp contDiff_snd.fst |>.sub
        ((contDiff_apply ℝ ℝ (1 : Fin 2)).comp (h.1.comp contDiff_fst))
    · show ContDiff ℝ ∞ fun e : Ambient 2 2 0 => e.2.2 0 - 1
      fun_prop
  · intro y
    refine ⟨(0, ![y 0, y 1], fun _ => y 2), ?_⟩
    rw [fderiv_graphEquation h.1]
    funext i
    fin_cases i <;> simp
  · ext e
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, h2⟩
      refine ⟨?_, h2⟩
      have hsum : y.2.2.1 0 = 1 := by
        have := y.2.2.2
        rwa [Fin.sum_univ_one] at this
      funext i
      fin_cases i
      · exact sub_eq_zero.2 (congrFun hy.1 0)
      · exact sub_eq_zero.2 (congrFun hy.1 1)
      · exact sub_eq_zero.2 hsum
    · rintro ⟨h1, h2⟩
      have h0 : e.2.1 0 - g e.1 0 = 0 := congrFun h1 0
      have h0' : e.2.1 1 - g e.1 1 = 0 := congrFun h1 1
      have hs : e.2.2 0 - 1 = 0 := congrFun h1 2
      let z : Total 2 2 0 := (e.1, e.2.1, ⟨e.2.2, by rw [Fin.sum_univ_one]; linarith⟩)
      exact ⟨⟨z, ⟨funext (Fin.forall_fin_two.2 ⟨sub_eq_zero.1 h0, sub_eq_zero.1 h0'⟩),
        (hW z).1 h2⟩, rfl⟩, h2⟩

/-- The graph is bounded in the plane. -/
theorem IsCutGraph.isBounded_fst (h : IsCutGraph I g) :
    Bornology.IsBounded (Prod.fst '' graphSurface I g) := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 2)).subset ?_
  rintro v ⟨x, hx, rfl⟩
  exact mem_closedBall_zero_iff.2 (h.2.1 x hx)

/-- The graph is closed over the box. -/
theorem IsCutGraph.mem_of_mem_closure (h : IsCutGraph I g) {x : Total 2 2 0}
    (hx : x ∈ closure (graphSurface I g)) (hbox : x.2 ∈ boxFamily I) : x ∈ graphSurface I g := by
  have hcl : IsClosed {y : Total 2 2 0 | y.2.1 = g y.1} :=
    isClosed_eq (by unfold HigherBord.Total; fun_prop)
      (h.1.continuous.comp (by unfold HigherBord.Total; fun_prop))
  exact ⟨closure_minimal (fun y hy => hy.1) hcl hx, hbox⟩

/-- The graph of `g` in the box of `I` as a bordism. -/
def PBordSimplex.graphSurface (I : ∀ i : Fin 2, IntSimplex (k i) 0)
    (g : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (h : IsCutGraph I g) : PBordSimplex 2 2 2 k 0 where
  I := I
  M := CobordismProgram.graphSurface I g
  subset_box _ hx := hx.2
  isBounded := h.isBounded_fst
  isClosed _ hx hbox := h.mem_of_mem_closure hx hbox
  proper _ hK hKc :=
    isCompact_inter_preimage_of_isBounded h.isBounded_fst
      (fun _ hx hbox => h.mem_of_mem_closure hx hbox) hK hKc
  submersion x hx := by
    refine ⟨⟨x, hx, rfl⟩, 3, graphEquation g, ?_, h.isLocalEquation hx,
      fun e he => (h.isLocalEquation hx).simplexProj_mem hx he, fun w hw => ⟨0, by simp, ?_⟩⟩
    · rw [finrank_ambient]
    · rw [eq_zero_of_mem_simplexDirection_zero hw, map_zero]
  cut_submersive i j x hx h1 h2 := by
    refine ⟨⟨x, hx, rfl⟩, 3, graphEquation g, ?_, h.isLocalEquation hx,
      fun e he => (h.isLocalEquation hx).cutProj_mem hx i he, fun w hw => ?_⟩
    · rw [finrank_ambient]
    · obtain ⟨u, hu⟩ :=
        h.2.2 i j x hx h1 h2 fun m => if hm : i ≤ m then w.1 ⟨m, hm⟩ else 0
      refine ⟨(u, fderiv ℝ g x.1 u, 0), ?_, Prod.ext (funext fun m => ?_)
        (eq_zero_of_mem_simplexDirection_zero hw.2).symm⟩
      · rw [fderiv_graphEquation h.1]
        funext a
        fin_cases a <;> simp [Total.toAmbient]
      · exact (hu m.1 m.2).trans (dif_pos m.2)

/-- A vector is tangent to the graph exactly when it is a graph of the derivative. -/
theorem IsCutGraph.mem_verticalSpace (h : IsCutGraph I g) {x : Total 2 2 0}
    (hx : x ∈ CobordismProgram.graphSurface I g) (u : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    u ∈ verticalSpace (CobordismProgram.graphSurface I g) x ↔ u.2 = fderiv ℝ g x.1 u.1 := by
  have hmem : x.toAmbient ∈ Total.toAmbient '' CobordismProgram.graphSurface I g := ⟨x, hx, rfl⟩
  change (u.1, u.2, (0 : Fin 1 → ℝ)) ∈
    tangentSpace (Total.toAmbient '' CobordismProgram.graphSurface I g) x.toAmbient ↔ _
  rw [tangentSpace_eq_ker (h.isLocalEquation hx) hmem, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, fderiv_graphEquation h.1]
  constructor
  · exact fun hu => funext (Fin.forall_fin_two.2
      ⟨sub_eq_zero.1 (congrFun hu 0), sub_eq_zero.1 (congrFun hu 1)⟩)
  · intro hu
    funext i
    fin_cases i
    · exact sub_eq_zero.2 (congrFun hu 0)
    · exact sub_eq_zero.2 (congrFun hu 1)
    · rfl

/-- The tangent planes of the graph are the copies of the plane. -/
def IsCutGraph.tangentEquiv (h : IsCutGraph I g) (x : CobordismProgram.graphSurface I g) :
    verticalSpace (CobordismProgram.graphSurface I g) x.1 ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun u := u.1.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := ⟨(a, fderiv ℝ g x.1.1 a), (h.mem_verticalSpace x.2 _).2 rfl⟩
  left_inv u := Subtype.ext (Prod.ext rfl ((h.mem_verticalSpace x.2 u.1).1 u.2).symm)
  right_inv _ := rfl

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

/-- The graph with the structure that sends the coordinates of the plane to those of a basis of
the fibre over one point. -/
def StrSimplex.graphSurface (I : ∀ i : Fin 2, IntSimplex (k i) 0)
    (g : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (h : IsCutGraph I g) (p : X)
    (e : OrthonormalBasis (Fin 2) ℝ (E p)) :
    StrSimplex (EuclideanSpace ℝ (Fin 2)) E 2 2 2 k 0 :=
  StrSimplex.ofContinuous (PBordSimplex.graphSurface I g h) (fun _ => p) continuous_const
    (fun x => (h.tangentEquiv x).trans e.toBasis.equivFun.symm)
    ((FiberBundle.totalSpaceMk_isInducing (EuclideanSpace ℝ (Fin 2)) E p).continuous.comp
      ((LinearMap.continuous_of_finiteDimensional
        (e.toBasis.equivFun.symm : (Fin 2 → ℝ) →ₗ[ℝ] E p)).comp
          (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))))

/-- The triples of the graph of a structured graph surface. -/
theorem StrSimplex.mem_graphInf_graphSurface (h : IsCutGraph I g) (p : X)
    (e : OrthonormalBasis (Fin 2) ℝ (E p))
    (z : GraphInf (EuclideanSpace ℝ (Fin 2)) E 2 0) :
    z ∈ (StrSimplex.graphSurface I g h p e).graphInf ↔
      ∃ (w a : Fin 2 → ℝ) (s : ExtSimplex 0), (g w, s) ∈ boxFamily I ∧
        z = (((extendZero 2 w, g w, s), (extendZero 2 a, fderiv ℝ g w a)),
          TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) p (a 0 • e 0 + a 1 • e 1)) := by
  have he : ∀ a : Fin 2 → ℝ, e.toBasis.equivFun.symm a = a 0 • e 0 + a 1 • e 1 := fun a => by
    simp [← e.sum_repr_symm, Fin.sum_univ_two]
  constructor
  · rintro ⟨⟨⟨⟨w, t, s⟩, u⟩, ⟨ht, hb⟩, hu⟩, rfl⟩
    obtain rfl : t = g w := ht
    refine ⟨w, u.1, s, hb, Prod.ext (Prod.ext rfl (Prod.ext rfl
      ((h.mem_verticalSpace ⟨rfl, hb⟩ u).1 hu))) ?_⟩
    exact congrArg (TotalSpace.mk' _ p) (he u.1)
  · rintro ⟨w, a, s, hb, rfl⟩
    refine ⟨⟨((w, g w, s), (a, fderiv ℝ g w a)), ⟨rfl, hb⟩,
      (h.mem_verticalSpace ⟨rfl, hb⟩ _).2 rfl⟩, Prod.ext rfl ?_⟩
    exact congrArg (TotalSpace.mk' _ p) (he a)

end CobordismProgram
