/-
Principal bundles over a sphere glued at one point.
-/
import Canon.Lemmas.ComplementaryLemmas.MarkedBundle.Reglue
import Canon.Lemmas.SingularHomology.SphereTopology
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Principal bundles over a sphere glued at one point

* `PrincipalBundle.exists_sphere`: a map from the unit sphere to a group that is not null-homotopic
  gives a principal bundle over the sphere of the next dimension that is trivialised off one point,
  but has no section.
-/

open Bundle MulOpposite Set Topology Metric Module

namespace PrincipalBundle

/-- A map of the unit sphere extends to the complement of the origin. -/
theorem exists_radial {W X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace X]
    [Nonempty X] (u : C(sphere (0 : W) 1, X)) :
    ∃ U : W → X, ContinuousOn U {0}ᶜ ∧ ∀ x : sphere (0 : W) 1, U x = u x := by
  classical
  let e := homeomorphUnitSphereProd W
  refine ⟨fun x => if h : x = 0 then Classical.arbitrary X else u (e ⟨x, h⟩).1, ?_, fun x => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (u.continuous.comp (continuous_fst.comp e.continuous)).congr fun x => ?_
    exact Eq.symm (dif_neg (mem_compl_singleton_iff.1 x.2))
  · refine (dif_neg (ne_zero_of_mem_unit_sphere x)).trans (congrArg u (Subtype.ext ?_))
    simp [e]

/-- A map of the unit sphere to the group that is not null-homotopic glues a principal bundle over
the sphere of the next dimension which is trivialised off one point, but has no section. -/
theorem exists_sphere {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fact (finrank ℝ V = n + 1)] (a : sphere (0 : V) 1) {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {u : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, G)}
    (hu : ¬ u.Nullhomotopic) :
    ∃ (P : PrincipalBundle.{0} G (sphere (0 : V) 1)) (c : P.E → G),
      ContinuousOn c (P.proj ⁻¹' {a}ᶜ) ∧ (∀ (g : G) q, c (op g • q) = c q * g) ∧
        ¬ ∃ σ : sphere (0 : V) 1 → P.E, Continuous σ ∧ ∀ x, P.proj (σ x) = x := by
  classical
  have hφ0 : stereographic' n (-a) a = 0 := by
    simp only [stereographic', OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      stereographic_neg_apply]
    exact map_zero (OrthonormalBasis.fromOrthogonalSpanSingleton n
      (ne_zero_of_mem_unit_sphere (-a))).repr
  set φ := stereographic' n (-a)
  have hφs : φ.source = {-a}ᶜ := stereographic'_source _
  have hφt : φ.target = univ := stereographic'_target _
  have hφc : ContinuousOn φ {-a}ᶜ := hφs ▸ φ.continuousOn
  have hmaps : MapsTo φ ({-a}ᶜ \ {a}) {0}ᶜ := fun x hx h => hx.2 <|
    φ.injOn (hφs ▸ hx.1) (hφs ▸ ne_neg_of_mem_unit_sphere ℝ a) (h.trans hφ0.symm)
  obtain ⟨U, hU, hUx⟩ := exists_radial u
  let P₀ := PrincipalBundle.trivial (sphere (0 : V) 1) G
  let t : sphere (0 : V) 1 → P₀.E := fun x => (x, (1 : G))
  have ht : Continuous t := continuous_id.prodMk continuous_const
  obtain ⟨P, Φ, h1, h2, h3, h4, h5⟩ := P₀.exists_reglue (L := {a}) (V := {-a}ᶜ) isClosed_singleton
    isOpen_compl_singleton (singleton_subset_iff.2 (ne_neg_of_mem_unit_sphere ℝ a)) ht.continuousOn
    (fun _ _ => rfl) (hU.comp (hφc.mono sdiff_subset) hmaps)
  have h6 : ∀ q, P.proj (Φ.symm q) = P₀.proj q := fun q => by rw [← h1, Φ.apply_symm_apply]
  have h7 : ∀ (g : G) q, Φ.symm (op g • q) = op g • Φ.symm q := fun g q =>
    Φ.symm_apply_eq.2 (by rw [h2, Φ.apply_symm_apply])
  have hs : ContinuousOn (fun x => Φ.symm (t x)) {a}ᶜ :=
    h4.comp ht.continuousOn fun x hx => hx
  refine ⟨P, fun q => (show sphere (0 : V) 1 × G from Φ q).2, continuous_snd.comp_continuousOn h3,
    fun g q => congrArg (fun q : sphere (0 : V) 1 × G => q.2) (h2 g q), ?_⟩
  rintro ⟨σ, hσ, hσp⟩
  obtain ⟨g, hg, hg'⟩ := P.exists_continuousOn_smul_eq hs hσ.continuousOn fun x _ =>
    (h6 _).trans (hσp x).symm
  obtain ⟨w, hw, hw'⟩ := P.exists_continuousOn_smul_eq h5 hσ.continuousOn fun x _ =>
    ((h6 _).trans (P₀.proj_smul _ _)).trans (hσp x).symm
  have key : ∀ x, x ≠ a → x ≠ -a → U (φ x) = g x * (w x)⁻¹ := fun x hx hx' => by
    have h8 := (hw' x hx').trans (hg' x hx).symm
    rw [h7, smul_smul, ← op_mul] at h8
    rw [eq_mul_inv_iff_mul_eq]
    exact P.smul_left_injective _ h8
  have hφi : ∀ x, φ (φ.symm x) = x := fun x => φ.right_inv (hφt ▸ mem_univ x)
  have ha : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, φ.symm x ≠ a := fun x h =>
    ne_zero_of_mem_unit_sphere x ((hφi x).symm.trans ((congrArg φ h).trans hφ0))
  have ha' : ∀ x, φ.symm x ∈ ({-a}ᶜ : Set (sphere (0 : V) 1)) := fun x =>
    hφs ▸ φ.map_target (hφt ▸ mem_univ x)
  have hφ' : Continuous φ.symm := continuousOn_univ.1 (hφt ▸ φ.continuousOn_symm)
  have := contractibleSpace_sphere_compl_singleton a
  have := contractibleSpace_sphere_compl_singleton (-a)
  let F : C(({a}ᶜ : Set (sphere (0 : V) 1)) × ({-a}ᶜ : Set (sphere (0 : V) 1)), G) :=
    ⟨fun p => g p.1 * (w p.2)⁻¹, (hg.domRestrict.comp continuous_fst).mul
      (hw.domRestrict.comp continuous_snd).inv⟩
  let ψ : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ({a}ᶜ : Set (sphere (0 : V) 1)) × ({-a}ᶜ : Set (sphere (0 : V) 1))) :=
    ⟨fun x => (⟨φ.symm x, ha x⟩, ⟨φ.symm x, ha' x⟩), by fun_prop⟩
  have hu' : u = F.comp ψ := ContinuousMap.ext fun x =>
    (hUx x).symm.trans ((congrArg U (hφi x)).symm.trans (key _ (ha x) (ha' x)))
  exact hu (hu' ▸ ((id_nullhomotopic _).comp_left ψ).comp_right F)

end PrincipalBundle
