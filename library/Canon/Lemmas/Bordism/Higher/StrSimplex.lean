import Canon.Bordism.Higher.StrSimplex
import Canon.Lemmas.Bordism.Higher.PBordSimplex
import Canon.Lemmas.Bordism.Higher.StrHomeomorph
import Canon.Lemmas.Bordism.Higher.TangentSpace

/-!
# Lemmas on vertical tangent spaces and structured simplices

The vertical tangent spaces of a family of embedded bordisms are unchanged by the two kinds of
structure maps: pulling the family back along a map of extended simplices, and cutting it down to
a smaller family of boxes.  Two structured simplices are equal when they have the same underlying
simplex and the same map to the total space of the bundle.
-/

open Bundle

namespace HigherBord

variable {r n d l m : ℕ} {k k' : Fin d → ℕ}

/-- Pulling a family of embedded bordisms back along the map of extended simplices induced by `f`
does not change its vertical tangent spaces. -/
theorem PBordSimplex.verticalSpace_spatial (σ : PBordSimplex r n d k l)
    (f : Fin (m + 1) → Fin (l + 1)) (x : Total r d m) (hx : Total.map f x ∈ σ.M) :
    verticalSpace (Total.map f ⁻¹' σ.M) x = verticalSpace σ.M (Total.map f x) := by
  obtain ⟨-, c, F, -, hF, -, hT⟩ := σ.submersion _ hx
  rw [Total.toAmbient_map] at hF hT
  have hsurj : ∀ y : Fin c → ℝ, ∃ e' : Ambient r d m,
      fderiv ℝ F (Ambient.map r d f x.toAmbient) (Ambient.map r d f e') = y := by
    intro y
    obtain ⟨e, rfl⟩ := hF.2.1 y
    obtain ⟨e', e₀, he₀, rfl⟩ := Ambient.exists_map_add f
      (LinearMap.ker (fderiv ℝ F (Ambient.map r d f x.toAmbient) : Ambient r d l →ₗ[ℝ] Fin c → ℝ))
      (fun h hh => by
        obtain ⟨e, he, hpe⟩ := hT h hh
        exact ⟨e, by simpa using he, hpe⟩) e
    refine ⟨e', ?_⟩
    have : fderiv ℝ F (Ambient.map r d f x.toAmbient) e₀ = 0 := by simpa using he₀
    rw [map_add, this, add_zero]
  have hmem : Ambient.map r d f x.toAmbient ∈ Total.toAmbient '' σ.M := ⟨_, hx, rfl⟩
  unfold verticalSpace
  rw [← Ambient.map_preimage_image, tangentSpace_preimage_linear (Ambient.map r d f) hmem hF hsurj,
    Total.toAmbient_map]
  ext a
  simp only [Submodule.mem_comap]
  have : (Ambient.map r d f : Ambient r d m →ₗ[ℝ] Ambient r d l)
      ((LinearMap.id.prodMap (LinearMap.inl ℝ (Fin d → ℝ) (Fin (m + 1) → ℝ))) a) =
      (LinearMap.id.prodMap (LinearMap.inl ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ))) a := by
    change Ambient.map r d f (a.1, a.2, 0) = (a.1, a.2, 0)
    rw [Ambient.map_apply, map_zero]
  rw [this]

/-- Cutting a family down to the part over a family of boxes does not change its vertical tangent
spaces at the points over these boxes. -/
theorem verticalSpace_inter_box (M : Set (Total r d l)) (I : ∀ i : Fin d, IntSimplex (k i) l)
    {x : Total r d l} (hx : x.2 ∈ boxFamily I) :
    verticalSpace (M ∩ Prod.snd ⁻¹' boxFamily I) x = verticalSpace M x := by
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box r I
  unfold verticalSpace
  rw [Total.image_inter_box M I hW, tangentSpace_inter_of_isOpen hWo ((hW x).2 hx)]

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

namespace StrSimplex

/-- The map from the vertical tangent bundle of a structured simplex to the total space of the
bundle is continuous. -/
theorem continuous_total (σ : StrSimplex F E r n d k l) : Continuous σ.total :=
  σ.continuous_triv

/-- The total map of a structured simplex takes equal values at equal points. -/
theorem total_congr (σ : StrSimplex F E r n d k l) {q q' : verticalBundle σ.M}
    (h : q.1 = q'.1) : σ.total q = σ.total q' := by
  obtain rfl : q = q' := Subtype.ext h
  rfl

/-- Two structured simplices with the same underlying simplex of embedded bordisms and the same
map to the total space of the bundle are equal. -/
theorem ext_total {σ τ : StrSimplex F E r n d k l}
    (h : σ.toPBordSimplex = τ.toPBordSimplex)
    (ht : ∀ q (hq : q ∈ verticalBundle σ.M) (hq' : q ∈ verticalBundle τ.M),
      σ.total ⟨q, hq⟩ = τ.total ⟨q, hq'⟩) : σ = τ := by
  obtain ⟨σ₀, σb, σbc, σt, σc⟩ := σ
  obtain ⟨τ₀, τb, τbc, τt, τc⟩ := τ
  dsimp only at h
  subst h
  have hbase : σb = τb := by
    funext x
    exact congrArg TotalSpace.proj
      (ht (x.1, 0) ⟨x.2, Submodule.zero_mem _⟩ ⟨x.2, Submodule.zero_mem _⟩)
  subst hbase
  have htriv : σt = τt := by
    funext x
    apply LinearEquiv.ext
    intro u
    exact TotalSpace.mk_inj.mp (ht (x.1, u.1) ⟨x.2, u.2⟩ ⟨x.2, u.2⟩)
  subst htriv
  rfl

end StrSimplex

section Union

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- The vertical tangent space at a point only depends on the family near the point: two families
that coincide in an open subset of the ambient vector space containing the point have the same
vertical tangent space there. -/
theorem verticalSpace_congr_inter {M N : Set (Total r d l)} {x : Total r d l}
    {W : Set (Ambient r d l)} (hW : IsOpen W) (hx : x.toAmbient ∈ W)
    (h : Total.toAmbient '' M ∩ W = Total.toAmbient '' N ∩ W) :
    verticalSpace M x = verticalSpace N x := by
  unfold verticalSpace
  rw [← tangentSpace_inter_of_isOpen hW hx, h, tangentSpace_inter_of_isOpen hW hx]

/-- In a finite family of simplices with the same intervals and pairwise disjoint manifolds, the
vertical tangent space of the union at a point of one of the manifolds is the vertical tangent
space of that manifold. -/
theorem PBordSimplex.verticalSpace_iUnion {ι : Type*} [Finite ι]
    (I : ∀ i : Fin d, IntSimplex (k i) l) (σ : ι → PBordSimplex r n d k l)
    (hI : ∀ β, (σ β).I = I) (hdisj : Pairwise (Function.onFun Disjoint fun β => (σ β).M))
    (β : ι) (x : Total r d l) (hx : x ∈ (σ β).M) :
    verticalSpace (⋃ γ, (σ γ).M) x = verticalSpace (σ β).M x := by
  obtain ⟨W, hW, hxW, hWeq⟩ := PBordSimplex.exists_isOpen_iUnion_inter I σ hI hdisj β x hx
  exact (verticalSpace_congr_inter hW hxW hWeq).symm

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- The union of a finite family of structured simplices with the same intervals and pairwise
disjoint manifolds: a structured simplex with these intervals whose manifold is the union of the
manifolds and whose structure restricts to the given one on each of them. -/
theorem StrSimplex.exists_iUnion {ι : Type*} [Finite ι] (I : ∀ i : Fin d, IntSimplex (k i) l)
    (σ : ι → StrSimplex F E r n d k l) (hI : ∀ β, (σ β).I = I)
    (hdisj : Pairwise (Function.onFun Disjoint fun β => (σ β).M)) :
    ∃ τ : StrSimplex F E r n d k l, τ.I = I ∧ τ.M = ⋃ β, (σ β).M ∧
      ∀ (β : ι) (q : verticalBundle (σ β).M) (h : q.1 ∈ verticalBundle τ.M),
        τ.total ⟨q.1, h⟩ = (σ β).total q := by
  obtain ⟨⟨I', M', h1, h2, h3, h4, h5, h6⟩, hτI, hτM⟩ :=
    PBordSimplex.exists_iUnion I (fun β => (σ β).toPBordSimplex) hI hdisj
  dsimp only at hτI hτM
  subst hτI
  subst hτM
  -- the index of the manifold containing a point of the union
  choose idx hidx using fun x : ↥(⋃ β, (σ β).M) => Set.mem_iUnion.1 x.2
  have huniq : ∀ (x : ↥(⋃ β, (σ β).M)) (β : ι), x.1 ∈ (σ β).M → idx x = β := by
    intro x β hx
    by_contra hne
    exact Set.disjoint_left.1 (hdisj hne) (hidx x) hx
  have hvert : ∀ (β : ι) (x : Total r d l), x ∈ (σ β).M →
      verticalSpace (⋃ γ, (σ γ).M) x = verticalSpace (σ β).M x := fun β x hx =>
    PBordSimplex.verticalSpace_iUnion I' (fun β => (σ β).toPBordSimplex) hI hdisj β x hx
  -- the candidate total map
  let tot : verticalBundle (⋃ γ, (σ γ).M) → TotalSpace F E := fun p =>
    (σ (idx ⟨p.1.1, p.2.1⟩)).total
      ⟨p.1, hidx ⟨p.1.1, p.2.1⟩, hvert _ _ (hidx ⟨p.1.1, p.2.1⟩) ▸ p.2.2⟩
  have hagree : ∀ (β : ι) (p : verticalBundle (⋃ γ, (σ γ).M))
      (hp : p.1 ∈ verticalBundle (σ β).M), tot p = (σ β).total ⟨p.1, hp⟩ := by
    intro β p hp
    have key : ∀ (γ : ι) (_ : γ = β) (hq : p.1 ∈ verticalBundle (σ γ).M),
        (σ γ).total ⟨p.1, hq⟩ = (σ β).total ⟨p.1, hp⟩ := by
      rintro γ rfl hq
      rfl
    exact key _ (huniq ⟨p.1.1, p.2.1⟩ β hp.1) _
  have hcont : Continuous tot := by
    rw [continuous_iff_continuousAt]
    intro p
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 p.2.1
    obtain ⟨W, hW, hxW, hWeq⟩ := PBordSimplex.exists_isOpen_iUnion_inter I'
      (fun β => (σ β).toPBordSimplex) hI hdisj β p.1.1 hβ
    let U : Set (verticalBundle (⋃ γ, (σ γ).M)) := {p' | p'.1.1.toAmbient ∈ W}
    have hU : IsOpen U :=
      hW.preimage (Total.continuous_toAmbient.comp (continuous_fst.comp continuous_subtype_val))
    have hmem : ∀ p' ∈ U, p'.1 ∈ verticalBundle (σ β).M := by
      intro p' hp'
      have hin : p'.1.1.toAmbient ∈ Total.toAmbient '' (σ β).M ∩ W := by
        rw [hWeq]
        exact ⟨⟨_, p'.2.1, rfl⟩, hp'⟩
      obtain ⟨⟨y, hy, hyx⟩, -⟩ := hin
      have hyeq : y = p'.1.1 := Total.toAmbient_injective hyx
      have hM : p'.1.1 ∈ (σ β).M := hyeq ▸ hy
      exact ⟨hM, hvert β _ hM ▸ p'.2.2⟩
    have hon : ContinuousOn tot U := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hφ : Continuous fun p' : U => (⟨p'.1.1, hmem p'.1 p'.2⟩ : verticalBundle (σ β).M) :=
        Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
      have heq : U.domRestrict tot = fun p' : U =>
          (σ β).total (⟨p'.1.1, hmem p'.1 p'.2⟩ : verticalBundle (σ β).M) := by
        funext p'
        exact hagree β p'.1 (hmem p'.1 p'.2)
      rw [heq]
      exact (σ β).continuous_total.comp hφ
    exact hon.continuousAt (hU.mem_nhds hxW)
  -- the map to the base agrees near each point with that of one of the simplices
  have hbagree : ∀ (β : ι) (x : ↥(⋃ γ, (σ γ).M)) (hx : x.1 ∈ (σ β).M),
      (σ (idx x)).base ⟨x.1, hidx x⟩ = (σ β).base ⟨x.1, hx⟩ := by
    intro β x hx
    have key : ∀ (γ : ι) (_ : γ = β) (hq : x.1 ∈ (σ γ).M),
        (σ γ).base ⟨x.1, hq⟩ = (σ β).base ⟨x.1, hx⟩ := by
      rintro γ rfl hq
      rfl
    exact key _ (huniq x β hx) _
  have hbcont : Continuous fun x : ↥(⋃ γ, (σ γ).M) => (σ (idx x)).base ⟨x.1, hidx x⟩ := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 x.2
    obtain ⟨W, hW, hxW, hWeq⟩ := PBordSimplex.exists_isOpen_iUnion_inter I'
      (fun β => (σ β).toPBordSimplex) hI hdisj β x.1 hβ
    let U : Set ↥(⋃ γ, (σ γ).M) := {x' | x'.1.toAmbient ∈ W}
    have hU : IsOpen U := hW.preimage (Total.continuous_toAmbient.comp continuous_subtype_val)
    have hmem : ∀ x' ∈ U, x'.1 ∈ (σ β).M := by
      intro x' hx'
      have hin : x'.1.toAmbient ∈ Total.toAmbient '' (σ β).M ∩ W := by
        rw [hWeq]
        exact ⟨⟨_, x'.2, rfl⟩, hx'⟩
      obtain ⟨⟨y, hy, hyx⟩, -⟩ := hin
      exact Total.toAmbient_injective hyx ▸ hy
    have hon : ContinuousOn (fun x : ↥(⋃ γ, (σ γ).M) => (σ (idx x)).base ⟨x.1, hidx x⟩) U := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hφ : Continuous fun x' : U => (⟨x'.1.1, hmem x'.1 x'.2⟩ : (σ β).M) :=
        Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
      have heq : U.domRestrict (fun x : ↥(⋃ γ, (σ γ).M) => (σ (idx x)).base ⟨x.1, hidx x⟩) =
          fun x' : U => (σ β).base ⟨x'.1.1, hmem x'.1 x'.2⟩ := by
        funext x'
        exact hbagree β x'.1 (hmem x'.1 x'.2)
      rw [heq]
      exact (σ β).continuous_base.comp hφ
    exact hon.continuousAt (hU.mem_nhds hxW)
  refine ⟨StrSimplex.ofContinuous ⟨I', ⋃ β, (σ β).M, h1, h2, h3, h4, h5, h6⟩
    (fun x => (σ (idx x)).base ⟨x.1, hidx x⟩) hbcont
    (fun x => (LinearEquiv.ofEq _ _ (hvert (idx x) x.1 (hidx x))).trans
      ((σ (idx x)).triv ⟨x.1, hidx x⟩)) hcont, rfl, rfl, ?_⟩
  intro β q h
  exact hagree β ⟨q.1, h⟩ q.2

end Union

end HigherBord
