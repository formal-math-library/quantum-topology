/-
Functionals on three-chains descend to the base of a principal bundle.
-/
import Canon.Lemmas.ChernSimons.DataIndependence.Collapse
import Canon.Lemmas.ChernSimons.DataIndependence.FaceExtension
import Canon.Lemmas.ChernSimons.DataIndependence.SimplexLift
import Canon.Lemmas.Gauge.FlatHolonomy.Continuity

/-!
# Functionals on three-chains descend to the base of a principal bundle

Let `V` be a smooth principal `G`-bundle over `C`, let `P → V` and `P → N` be smooth equivariant
maps, the first of them injective, and let every map to `N` that is smooth near a compact subset of
a vector space of dimension at most three extend smoothly. A functional on the three-chains of `N`
that vanishes on cycles and does not change when the group acts then comes from a functional on the
three-chains of `C` that vanishes on boundaries: both have the same value on a chain of `P` whose
image in `C` is a cycle.

The simplices of `V` are carried to simplices of `N` one dimension after the other. The simplices
of `P` and the action of the group prescribe the values; elsewhere the values on the faces extend,
after a collapse of the simplex onto itself that is constant across its faces.

## Main results

* `PrincipalBundle.IsSmooth.exists_functional_descent`: the functional on the chains of `C`.
-/

open Set MulOpposite Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace PrincipalBundle

variable {EG HG : Type} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {I : ModelWithCorners ℝ EG HG} {G : Type} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  [LieGroup I ∞ G]
  {EC HC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
  {IC : ModelWithCorners ℝ EC HC} {C : Type} [TopologicalSpace C] [ChartedSpace HC C]
  {EV HV : Type} [NormedAddCommGroup EV] [NormedSpace ℝ EV] [TopologicalSpace HV]
  {IV : ModelWithCorners ℝ EV HV} {V : PrincipalBundle.{0} G C} [ChartedSpace HV V.E]
  {EN HN : Type} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {J : ModelWithCorners ℝ EN HN} {N : Type} [TopologicalSpace N] [ChartedSpace HN N]
  {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : Type} [TopologicalSpace P] [ChartedSpace HP P]

/-- The faces of the values of `τ'` are, after a collapse, the values of `τ` on the faces. -/
def RestrictsToFaces {k : ℕ} (τ' : SmoothSimplex IV V.E (k + 1) → SmoothSimplex J N (k + 1))
    (τ : SmoothSimplex IV V.E k → SmoothSimplex J N k) : Prop :=
  ∀ σ (i : Fin (k + 2)) (x : stdSimplex ℝ (Fin (k + 1))),
    (τ' σ).1 (stdSimplex.map i.succAbove x) = (τ (σ.comap i.succAbove)).1 (faceCollapse x.1)

/-- The values of `τ` on the faces of a simplex agree where the faces meet. -/
def AgreesOnFaces {k : ℕ} (τ : SmoothSimplex IV V.E k → SmoothSimplex J N k) : Prop :=
  ∀ (σ : SmoothSimplex IV V.E (k + 1)) (i j : Fin (k + 2)) (x y : stdSimplex ℝ (Fin (k + 1))),
    stdSimplex.map i.succAbove x = stdSimplex.map j.succAbove y →
      (τ (σ.comap i.succAbove)).1 x = (τ (σ.comap j.succAbove)).1 y

/-- In dimension zero there is no condition. -/
theorem agreesOnFaces_zero (τ : SmoothSimplex IV V.E 0 → SmoothSimplex J N 0) :
    AgreesOnFaces τ := by
  intro σ i j x y hxy
  have : Subsingleton (stdSimplex ℝ (Fin (0 + 1))) :=
    inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
  have hij : i = j := by
    by_contra hij
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij
    have h := map_succAbove_apply j y l
    rw [← hxy, map_succAbove_apply_self] at h
    have h1 := y.2.2
    rw [Fin.sum_univ_one, ← Subsingleton.elim l 0] at h1
    exact zero_ne_one (h.trans h1)
  rw [hij, Subsingleton.elim x y]

/-- Values with prescribed faces agree on the faces of the simplices of the next dimension. -/
theorem RestrictsToFaces.agreesOnFaces {k : ℕ}
    {τ' : SmoothSimplex IV V.E (k + 1) → SmoothSimplex J N (k + 1)}
    {τ : SmoothSimplex IV V.E k → SmoothSimplex J N k} (h : RestrictsToFaces τ' τ) :
    AgreesOnFaces τ' := by
  intro σ i j x y hxy
  obtain rfl | hij := eq_or_ne i j
  · have : x = y := Subtype.ext (funext fun l => by
      rw [← map_succAbove_apply i x, ← map_succAbove_apply i y, hxy])
    rw [this]
  · obtain ⟨i', j', z, rfl, rfl, hc⟩ := exists_common_face hij hxy
    rw [h, h, SmoothSimplex.comap_comap, SmoothSimplex.comap_comap, hc]

variable [MulAction Gᵐᵒᵖ N]

/-- A map `τ` from the simplices of the total space of `V` to those of `N` that commutes with the
action of the group and takes the image of a simplex of `P` under `Φ` to its image under `Ψ`, both
after collapses. -/
structure IsSimplexTransport (Φ : P → V.E) (Ψ : P → N) {k : ℕ}
    (τ : SmoothSimplex IV V.E k → SmoothSimplex J N k) : Prop where
  /-- It commutes with the action. -/
  smul : ∀ (σ σ' : SmoothSimplex IV V.E k) (u : stdSimplex ℝ (Fin (k + 1)) → G),
    (∀ x, σ'.1 x = op (u x) • σ.1 x) →
      ∀ x, (τ σ').1 x = op (u (faceCollapseIter k x.1)) • (τ σ).1 x
  /-- Its values on the simplices of `P`. -/
  map : ∀ (ρ : SmoothSimplex IP P k) (σ : SmoothSimplex IV V.E k), (∀ x, σ.1 x = Φ (ρ.1 x)) →
    ∀ x, (τ σ).1 x = Ψ (ρ.1 (faceCollapseIter k x.1))

variable [IsManifold IC ∞ C] [IsManifold IV ∞ V.E] [MulAction Gᵐᵒᵖ P] (hV : V.IsSmooth IC I IV)
  (hext : HasSmoothExtensions J N) (hN : ContMDiff (J.prod I) J ∞ fun q : N × G => op q.2 • q.1)
  {Φ : P → V.E} {Ψ : P → N} (hΦ : ContMDiff IP IV ∞ Φ) (hΨ : ContMDiff IP J ∞ Ψ)
  (hinj : Function.Injective Φ) (hΦG : ∀ (g : G) p, Φ (op g • p) = op g • Φ p)
  (hΨG : ∀ (g : G) p, Ψ (op g • p) = op g • Ψ p)
include hV hext hN hΦ hΨ hinj hΦG hΨG

/-- Values at one simplex over each simplex of the base, which may be chosen from a relation `F`
that the simplices of `P` satisfy, extend to all simplices. -/
theorem exists_isSimplexTransport {k : ℕ} (hk : k ≤ 3)
    (F : SmoothSimplex IV V.E k → SmoothSimplex J N k → Prop) (hF : ∀ σ, ∃ ν, F σ ν)
    (hFP : ∀ (ρ : SmoothSimplex IP P k) σ ν, (∀ x, σ.1 x = Φ (ρ.1 x)) →
      (∀ x, ν.1 x = Ψ (ρ.1 (faceCollapseIter k x.1))) → F σ ν) :
    ∃ τ : SmoothSimplex IV V.E k → SmoothSimplex J N k, IsSimplexTransport (IP := IP) Φ Ψ τ ∧
      ∀ σ', ∃ σ ν, F σ ν ∧ ∃ u : stdSimplex ℝ (Fin (k + 1)) → G, (∀ x, σ'.1 x = op (u x) • σ.1 x) ∧
        ∀ x, (τ σ').1 x = op (u (faceCollapseIter k x.1)) • ν.1 x := by
  have h₀ (b : SmoothSimplex IC C k) : ∃ (σ : SmoothSimplex IV V.E k) (ν : SmoothSimplex J N k),
      (∀ x, V.proj (σ.1 x) = b.1 x) ∧ F σ ν ∧
        ∀ ρ' : SmoothSimplex IP P k, (∀ x, V.proj (Φ (ρ'.1 x)) = b.1 x) →
          ∃ ρ : SmoothSimplex IP P k, (∀ x, σ.1 x = Φ (ρ.1 x)) ∧
            ∀ x, ν.1 x = Ψ (ρ.1 (faceCollapseIter k x.1)) := by
    by_cases h : ∃ ρ : SmoothSimplex IP P k, ∀ x, V.proj (Φ (ρ.1 x)) = b.1 x
    · obtain ⟨ρ, hρ⟩ := h
      have hν := (ρ.map hΨ).collapse_apply hk k
      exact ⟨ρ.map hΦ, _, hρ, hFP ρ _ _ (fun _ => rfl) hν, fun _ _ => ⟨ρ, fun _ => rfl, hν⟩⟩
    · obtain ⟨σ, hσ⟩ := hV.exists_simplex_lift b
      obtain ⟨ν, hν⟩ := hF σ
      exact ⟨σ, ν, fun x => congrFun (congrArg Subtype.val hσ) x, hν,
        fun ρ' h' => (h ⟨ρ', h'⟩).elim⟩
  choose L ν hL hLF hLP using h₀
  have hu (σ' : SmoothSimplex IV V.E k) (x : stdSimplex ℝ (Fin (k + 1))) :
      ∃ g : G, op g • (L (σ'.map hV.contMDiff_proj)).1 x = σ'.1 x :=
    V.exists_smul_eq (hL _ x)
  choose u hu using hu
  have hτ (σ' : SmoothSimplex IV V.E k) : ∃ τ : SmoothSimplex J N k,
      ∀ x, τ.1 x = op (u σ' (faceCollapseIter k x.1)) • (ν (σ'.map hV.contMDiff_proj)).1 x := by
    obtain ⟨n, hn, hnν⟩ := (ν (σ'.map hV.contMDiff_proj)).exists_contMDiff_extension hext hk
    have hκ : ContMDiff 𝓘(ℝ, Fin k → ℝ) I ∞ fun v => u σ' (faceCollapseIter k (barycentric v)) :=
      hV.contMDiff_of_smul_eq ((L (σ'.map hV.contMDiff_proj)).contMDiff_faceCollapseIter hk k)
        (σ'.contMDiff_faceCollapseIter hk k) fun v => hu σ' _
    refine ⟨(SmoothSimplex.standard k).map (hN.comp (hn.prodMk hκ)), fun x => ?_⟩
    show op (u σ' (faceCollapseIter k (barycentric (Fin.tail x.1)))) • n (Fin.tail x.1) = _
    rw [barycentric_tail x.2.2, hnν]
  choose τ hτ using hτ
  refine ⟨τ, ⟨fun σ σ' w hw x => ?_, fun ρ σ hσ x => ?_⟩, fun σ' =>
    ⟨_, _, hLF _, u σ', fun x => (hu σ' x).symm, hτ σ'⟩⟩
  · have hp : σ'.map hV.contMDiff_proj = σ.map hV.contMDiff_proj := Subtype.ext (funext fun x => by
      show V.proj (σ'.1 x) = V.proj (σ.1 x)
      rw [hw, V.proj_smul])
    have hg (z : stdSimplex ℝ (Fin (k + 1))) : op (u σ' z) = op (w z) * op (u σ z) := by
      refine congrArg op (V.smul_left_injective ((L (σ.map hV.contMDiff_proj)).1 z) ?_ :
        u σ' z = u σ z * w z)
      have h := hu σ' z
      rw [hp, hw z, ← hu σ z, ← mul_smul] at h
      exact h
    rw [hτ, hτ, hp, hg, mul_smul]
  · obtain ⟨ρ', h1, h2⟩ := hLP (σ.map hV.contMDiff_proj) ρ fun x => by rw [← hσ]; rfl
    have hρ (z : stdSimplex ℝ (Fin (k + 1))) : op (u σ z) • ρ'.1 z = ρ.1 z :=
      hinj (by rw [hΦG, ← h1, hu, hσ])
    rw [hτ, h2, ← hΨG, hρ]

/-- A transport extends one dimension higher. -/
theorem IsSimplexTransport.exists_restrictsToFaces {k : ℕ} (hk : k ≤ 2)
    {τ : SmoothSimplex IV V.E k → SmoothSimplex J N k} (hτ : IsSimplexTransport (IP := IP) Φ Ψ τ)
    (hf : AgreesOnFaces τ) :
    ∃ τ' : SmoothSimplex IV V.E (k + 1) → SmoothSimplex J N (k + 1),
      IsSimplexTransport (IP := IP) Φ Ψ τ' ∧ RestrictsToFaces τ' τ := by
  obtain ⟨τ', hτ', h⟩ := exists_isSimplexTransport hV hext hN hΦ hΨ hinj hΦG hΨG
    (Nat.succ_le_succ hk)
    (fun σ ν => ∀ (i : Fin (k + 2)) (x : stdSimplex ℝ (Fin (k + 1))),
      ν.1 (stdSimplex.map i.succAbove x) = (τ (σ.comap i.succAbove)).1 (faceCollapse x.1))
    (fun σ => hext.exists_simplex_of_faces hk _ (hf σ)) fun ρ σ ν hσ hν i x => by
      rw [hν, hτ.map (ρ.comap i.succAbove) _ fun z => hσ _, faceCollapseIter_map_succAbove hk]
      rfl
  refine ⟨τ', hτ', fun σ' i x => ?_⟩
  obtain ⟨σ, ν, hν, u, hu, hτu⟩ := h σ'
  rw [hτu, hν, hτ.smul (σ.comap i.succAbove) (σ'.comap i.succAbove)
    (fun z => u (stdSimplex.map i.succAbove z)) (fun z => hu _), faceCollapseIter_map_succAbove hk]
  rfl

/-- There are transports in dimensions two and three that belong to each other. -/
theorem exists_isSimplexTransport_three [Nonempty N] :
    ∃ (τ : SmoothSimplex IV V.E 3 → SmoothSimplex J N 3)
      (τ₂ : SmoothSimplex IV V.E 2 → SmoothSimplex J N 2),
      IsSimplexTransport (IP := IP) Φ Ψ τ ∧ RestrictsToFaces τ τ₂ := by
  obtain ⟨τ₀, hτ₀, -⟩ := exists_isSimplexTransport hV hext hN hΦ hΨ hinj hΦG hΨG (Nat.zero_le 3)
    (fun _ _ => True) (fun _ => ⟨(SmoothSimplex.standard 0).map
      (contMDiff_const (c := Classical.arbitrary N)), ⟨⟩⟩) fun _ _ _ _ _ => ⟨⟩
  obtain ⟨τ₁, hτ₁, h₁⟩ := hτ₀.exists_restrictsToFaces hV hext hN hΦ hΨ hinj hΦG hΨG
    (Nat.zero_le 2) (agreesOnFaces_zero τ₀)
  obtain ⟨τ₂, hτ₂, h₂⟩ := hτ₁.exists_restrictsToFaces hV hext hN hΦ hΨ hinj hΦG hΨG one_le_two
    h₁.agreesOnFaces
  obtain ⟨τ, hτ, h⟩ := hτ₂.exists_restrictsToFaces hV hext hN hΦ hΨ hinj hΦG hΨG le_rfl
    h₂.agreesOnFaces
  exact ⟨τ, τ₂, hτ, h⟩

open Classical in
/-- **Functionals on three-chains descend to the base.** A functional on the three-chains of `N`
that vanishes on cycles and is invariant under the group has the same values on the chains of `P`
whose image in the base `C` of `V` is a cycle as a functional on the three-chains of `C` that
vanishes on boundaries. -/
theorem IsSmooth.exists_functional_descent [IsManifold J ∞ N] [Nonempty N] {A : Type*}
    [AddCommGroup A] (T : (SmoothSimplex J N 3 →₀ ℤ) →+ A)
    (hT : ∀ c, chainBoundary 2 c = 0 → T c = 0)
    (hTG : ∀ ν ν' : SmoothSimplex J N 3, (∀ x, ∃ g : G, ν'.1 x = op g • ν.1 x) →
      T (Finsupp.single ν 1) = T (Finsupp.single ν' 1)) :
    ∃ U : (SmoothSimplex IC C 3 →₀ ℤ) →+ A, (∀ w, U (chainBoundary 3 w) = 0) ∧
      ∀ y : SmoothSimplex IP P 3 →₀ ℤ,
        chainBoundary 2 (pushChain (hV.contMDiff_proj.comp hΦ) 3 y) = 0 →
          U (pushChain (hV.contMDiff_proj.comp hΦ) 3 y) = T (pushChain hΨ 3 y) := by
  obtain ⟨τ, τ₂, hτ, hr⟩ := exists_isSimplexTransport_three hV hext hN hΦ hΨ hinj hΦG hΨG
  obtain ⟨W, hW, hWG⟩ := exists_apply_collapse_sub hext T hT 3
  choose L hL using fun σ : SmoothSimplex IC C 3 => hV.exists_simplex_lift σ
  let U : (SmoothSimplex IC C 3 →₀ ℤ) →+ A :=
    T.comp (Finsupp.mapDomain.addMonoidHom fun σ => τ (L σ))
  have hU (σ : SmoothSimplex IV V.E 3) : U (Finsupp.single (σ.map hV.contMDiff_proj) 1) =
      T (Finsupp.single (τ σ) 1) := by
    choose u hu using fun x => V.exists_smul_eq
      (congrFun (congrArg Subtype.val (hL (σ.map hV.contMDiff_proj))) x :
        V.proj ((L (σ.map hV.contMDiff_proj)).1 x) = V.proj (σ.1 x))
    exact (congrArg T Finsupp.mapDomain_single).trans
      (hTG _ _ fun x => ⟨_, hτ.smul _ σ u (fun x => (hu x).symm) x⟩)
  have hUc (c : SmoothSimplex IV V.E 3 →₀ ℤ) : U (pushChain hV.contMDiff_proj 3 c) =
      T (Finsupp.mapDomain τ c) := by
    refine DFunLike.congr_fun (Finsupp.addHom_ext' fun σ => AddMonoidHom.ext_int ?_ :
      U.comp (pushChain hV.contMDiff_proj 3).toAddMonoidHom =
        T.comp (Finsupp.mapDomain.addMonoidHom τ)) c
    exact (congrArg U (pushChain_single _ σ 1)).trans
      ((hU σ).trans (congrArg T Finsupp.mapDomain_single).symm)
  have hτc (c : SmoothSimplex IV V.E 3 →₀ ℤ) : chainBoundary 2 (Finsupp.mapDomain τ c) =
      Finsupp.mapDomain (fun σ => (τ₂ σ).collapse (by norm_num) 0) (chainBoundary 2 c) := by
    refine DFunLike.congr_fun (Finsupp.addHom_ext' fun σ => AddMonoidHom.ext_int ?_ :
      (chainBoundary 2).toAddMonoidHom.comp (Finsupp.mapDomain.addMonoidHom τ) =
        (Finsupp.mapDomain.addMonoidHom fun σ => (τ₂ σ).collapse (by norm_num) 0).comp
          (chainBoundary 2).toAddMonoidHom) c
    show chainBoundary 2 (Finsupp.mapDomain τ (Finsupp.single σ 1)) =
      Finsupp.mapDomain.addMonoidHom (fun σ => (τ₂ σ).collapse (by norm_num) 0)
        (chainBoundary 2 (Finsupp.single σ 1))
    rw [Finsupp.mapDomain_single, chainBoundary_single, chainBoundary_single, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul]
    refine congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) (Eq.trans ?_ Finsupp.mapDomain_single.symm)
    refine congrArg (Finsupp.single · 1) (Subtype.ext (funext fun x => ?_))
    exact (hr σ i x).trans ((τ₂ _).collapse_apply (by norm_num) 0 x).symm
  refine ⟨U, fun w => ?_, fun y hy => ?_⟩
  · refine DFunLike.congr_fun (Finsupp.addHom_ext' fun κ => AddMonoidHom.ext_int ?_ :
      U.comp (chainBoundary 3).toAddMonoidHom = 0) w
    obtain ⟨σ, rfl⟩ := hV.exists_simplex_lift κ
    show U (chainBoundary 3 (Finsupp.single (σ.map hV.contMDiff_proj) 1)) = 0
    rw [← pushChain_single, chainBoundary_pushChain, hUc]
    refine hT _ ((hτc _).trans ?_)
    rw [chainBoundary_chainBoundary, Finsupp.mapDomain_zero]
  · let w (b : SmoothSimplex IC C 2) : A :=
      if h : ∃ ρ : SmoothSimplex IP P 2, ρ.map (hV.contMDiff_proj.comp hΦ) = b then
        W (h.choose.map hΨ) else 0
    have hw (ρ : SmoothSimplex IP P 2) : w (ρ.map (hV.contMDiff_proj.comp hΦ)) =
        W (ρ.map hΨ) := by
      have h : ∃ ρ' : SmoothSimplex IP P 2, ρ'.map (hV.contMDiff_proj.comp hΦ) =
        ρ.map (hV.contMDiff_proj.comp hΦ) := ⟨ρ, rfl⟩
      refine (dif_pos h).trans (hWG (fun a b => ∃ g : G, b = op g • a) hTG _ _ fun x => ?_)
      obtain ⟨g, hg⟩ := V.exists_smul_eq
        (congrFun (congrArg Subtype.val h.choose_spec) x :
          V.proj (Φ (h.choose.1 x)) = V.proj (Φ (ρ.1 x)))
      exact ⟨g, (congrArg Ψ (hinj ((hΦG g _).trans hg))).symm.trans (hΨG g _)⟩
    have key := DFunLike.congr_fun (Finsupp.addHom_ext' fun ρ => AddMonoidHom.ext_int ?_ :
      U.comp (pushChain (hV.contMDiff_proj.comp hΦ) 3).toAddMonoidHom -
        T.comp (pushChain hΨ 3).toAddMonoidHom = (Finsupp.linearCombination ℤ w ∘ₗ
          chainBoundary 2 ∘ₗ pushChain (hV.contMDiff_proj.comp hΦ) 3).toAddMonoidHom) y
    · exact sub_eq_zero.1 (key.trans
        ((congrArg (Finsupp.linearCombination ℤ w) hy).trans (map_zero _)))
    · show U (pushChain _ 3 (Finsupp.single ρ 1)) - T (pushChain _ 3 (Finsupp.single ρ 1)) =
        Finsupp.linearCombination ℤ w (chainBoundary 2 (pushChain _ 3 (Finsupp.single ρ 1)))
      rw [pushChain_single, pushChain_single, chainBoundary_single, map_sum]
      refine (congrArg (· - _) (hU (ρ.map hΦ))).trans
        ((hW (ρ.map hΨ) _ (hτ.map ρ (ρ.map hΦ) fun _ => rfl)).trans
          (Finset.sum_congr rfl fun i _ => ?_))
      rw [map_zsmul, Finsupp.linearCombination_single, one_smul]
      exact congrArg _ (hw (ρ.comap i.succAbove)).symm

end PrincipalBundle
