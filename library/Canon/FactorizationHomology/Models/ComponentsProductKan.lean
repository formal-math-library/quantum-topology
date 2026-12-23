import Canon.FactorizationHomology.Models.ComponentsProduct
import Canon.FactorizationHomology.Models.KanOfTypes
import Canon.FactorizationHomology.Models.OpenDisks
import Canon.InfinityCat.Models.TypeProductsMonoidal

/-!
# The algebra of a commutative monoid is a left Kan extension from disks

For a commutative monoid `A`, the set of finitely supported functions from the connected
components of a finitary manifold `M` to `A` is the colimit of the sets of finitely supported
functions on the components of the finite disjoint unions of Euclidean spaces embedded in `M`.
The map `M ↦ (π₀ M →₀ A)` from `MfldOp n` to sets with the cartesian product, a symmetric
monoidal ∞-category whose tensor product is not the coproduct, is a left Kan extension of its
restriction to disks.

The proof moves labelled points.  A compatible family of functions on the disks over `M` gives
a function on the finite configurations of points of `M` labelled by `A`: the value of the
family on a small open disk around the points.  Moving one labelled point inside a sheet of an
open disk does not change it, so that, the components of `M` being connected, it only depends
on the sums of the labels over the components of `M`.

## Main results

* `FactorizationHomology.Mfld.exists_comp_eq_of_range_subset`: an embedding with image in the
  image of another factors through it.
* `FactorizationHomology.Mfld.existsUnique_finsupp_connectedComponents_desc`: the universal
  property of `π₀ M →₀ A` for the disks over `M`.
* `FactorizationHomology.leftKanExtendedFromDisks_components_free`: the map
  `M ↦ (π₀ M →₀ A)` is a left Kan extension of its restriction to disks.
* `FactorizationHomology.isDiskColimit_components_free_iff`: the colimits of the diagram of
  the disks over `M` for the disk algebra of `A` are the sets in bijection with `π₀ M →₀ A`.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Topology
  InfinityCat

namespace FactorizationHomology

/-- A function on finitely supported functions that does not change when one label is moved
between two points with the same image under a surjection `g` only depends on the pushforward
along `g`. -/
theorem finsupp_apply_eq_of_mapDomain_eq {X Y A b : Type*} [AddCommMonoid A] (g : X → Y)
    (hg : Function.Surjective g) (Λ : (X →₀ A) → b)
    (hΛ : ∀ (u : X →₀ A) (a : A) (p q : X), g p = g q →
      Λ (u + Finsupp.single p a) = Λ (u + Finsupp.single q a))
    {ω ω' : X →₀ A} (h : Finsupp.mapDomain g ω = Finsupp.mapDomain g ω') : Λ ω = Λ ω' := by
  let r : X → X := fun x => Function.surjInv hg (g x)
  have hr : ∀ x, g (r x) = g x := fun x => Function.surjInv_eq hg (g x)
  have key : ∀ ω u : X →₀ A, Λ (u + ω) = Λ (u + Finsupp.mapDomain r ω) := by
    intro ω
    induction ω using Finsupp.induction_linear with
    | zero =>
      intro u
      rw [Finsupp.mapDomain_zero]
    | add ω₁ ω₂ h₁ h₂ =>
      intro u
      calc Λ (u + (ω₁ + ω₂)) = Λ (u + ω₁ + ω₂) := congrArg Λ (add_assoc _ _ _).symm
        _ = Λ (u + ω₁ + Finsupp.mapDomain r ω₂) := h₂ _
        _ = Λ (u + Finsupp.mapDomain r ω₂ + ω₁) := congrArg Λ (add_right_comm _ _ _)
        _ = Λ (u + Finsupp.mapDomain r ω₂ + Finsupp.mapDomain r ω₁) := h₁ _
        _ = Λ (u + Finsupp.mapDomain r (ω₁ + ω₂)) := congrArg Λ (by
          rw [Finsupp.mapDomain_add, add_right_comm, add_assoc])
    | single p a =>
      intro u
      rw [Finsupp.mapDomain_single]
      exact hΛ u a p (r p) (hr p).symm
  have h1 : ∀ ω : X →₀ A, Λ ω = Λ (Finsupp.mapDomain r ω) := fun ω => by
    have h2 := key ω 0
    rwa [zero_add, zero_add] at h2
  have h3 : ∀ ω : X →₀ A, Finsupp.mapDomain r ω =
      Finsupp.mapDomain (Function.surjInv hg) (Finsupp.mapDomain g ω) := fun ω =>
    show Finsupp.mapDomain (Function.surjInv hg ∘ g) ω = _ from Finsupp.mapDomain_comp
  rw [h1 ω, h1 ω', h3 ω, h3 ω', h]

universe u

/-- An embedding whose image lies in the image of a second embedding factors through the
second embedding. -/
theorem Mfld.exists_comp_eq_of_range_subset {n : ℕ} {D' D M : Mfld.{u} n} (κ : D ⟶ M)
    (φ : D' ⟶ M) (h : Set.range φ.1 ⊆ Set.range κ.1) : ∃ j : D' ⟶ D, j ≫ κ = φ := by
  choose j₀ hj₀ using fun x : D' => h ⟨x, rfl⟩
  have hcomp : κ.1 ∘ j₀ = φ.1 := funext hj₀
  have hc : Continuous j₀ := κ.2.continuous_iff.2 (hcomp ▸ φ.1.continuous)
  have he : IsEmbedding j₀ := IsEmbedding.of_comp hc κ.1.continuous (hcomp ▸ φ.2)
  exact ⟨⟨⟨j₀, hc⟩, he⟩, Subtype.ext (ContinuousMap.ext hj₀)⟩

section Desc

variable {n : ℕ} {A : Type} [AddCommMonoid A]

/-- The components of the pushforward of a labelled configuration of points along an embedding
are the pushforward of its components along the map of components. -/
theorem mapDomain_components_map_mapDomain_mk {D' D : Mfld.{0} n} (j : D' ⟶ D) (ν : D' →₀ A) :
    Finsupp.mapDomain ((Mfld.components n).map j)
        (Finsupp.mapDomain (ConnectedComponents.mk : D' → ConnectedComponents D') ν) =
      Finsupp.mapDomain (ConnectedComponents.mk : D → ConnectedComponents D)
        (Finsupp.mapDomain j.1 ν) := by
  have h1 : ((Mfld.components n).map j ∘ ConnectedComponents.mk :
      D' → ConnectedComponents D) = ConnectedComponents.mk ∘ j.1 := rfl
  exact Finsupp.mapDomain_comp.symm.trans
    ((congrArg (fun f => Finsupp.mapDomain f ν) h1).trans Finsupp.mapDomain_comp)

variable {M : Mfld.{0} n} {b : Type}
  (γ : ∀ D : Mfld.{0} n, MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌) → (D ⟶ M) →
    (ConnectedComponents D →₀ A) → b)

/-- For a compatible family of functions on the disks over `M`, the value at a labelled
configuration of points of a disk only depends on the image of the configuration in `M`, when
compared with an open disk: the two disks contain a common smaller disk around the points. -/
theorem desc_mapDomain_mk_eq_of_isOpen_range
    (hγ : ∀ (D' D : Mfld.{0} n) (j : D' ⟶ D) (φ : D ⟶ M)
      (hD' : MfldOp.pt D' ∈ (DiskOp.{0} n).obj (op ⦋0⦌))
      (hD : MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌)) (c : ConnectedComponents D' →₀ A),
      γ D' hD' (j ≫ φ) c = γ D hD φ (Finsupp.mapDomain ((Mfld.components n).map j) c))
    {D : Mfld.{0} n} (hD : MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌)) (φ : D ⟶ M)
    (ν : D →₀ A) {D₁ : Mfld.{0} n} (hD₁ : MfldOp.pt D₁ ∈ (DiskOp.{0} n).obj (op ⦋0⦌))
    (κ : D₁ ⟶ M) (μ : D₁ →₀ A) (hκ : IsOpen (Set.range κ.1))
    (h : Finsupp.mapDomain φ.1 ν = Finsupp.mapDomain κ.1 μ) :
    γ D hD φ (Finsupp.mapDomain ConnectedComponents.mk ν) =
      γ D₁ hD₁ κ (Finsupp.mapDomain ConnectedComponents.mk μ) := by
  classical
  have hsupp : (ν.support : Set D) ⊆ φ.1 ⁻¹' Set.range κ.1 := by
    intro x hx
    have h1 : Finsupp.mapDomain φ.1 ν (φ.1 x) = ν x :=
      Finsupp.mapDomain_apply φ.2.injective ν x
    have h2 : φ.1 x ∈ (Finsupp.mapDomain κ.1 μ).support := by
      rw [← h, Finsupp.mem_support_iff, h1]
      exact Finsupp.mem_support_iff.1 hx
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h2)
    exact ⟨y, hy⟩
  obtain ⟨D₂, hD₂, j, -, hPj, hjO⟩ := D.exists_hom_isOpen_range
    (hκ.preimage φ.1.continuous) ν.support.finite_toSet hsupp
  obtain ⟨j', hj'⟩ := Mfld.exists_comp_eq_of_range_subset κ (j ≫ φ) (by
    rintro _ ⟨x, rfl⟩
    exact hjO ⟨x, rfl⟩)
  let ν₂ : D₂ →₀ A := Finsupp.comapDomain j.1 ν j.2.injective.injOn
  have hν₂ : Finsupp.mapDomain j.1 ν₂ = ν :=
    Finsupp.mapDomain_comapDomain j.1 j.2.injective ν hPj
  have hμ : Finsupp.mapDomain j'.1 ν₂ = μ := by
    apply Finsupp.mapDomain_injective κ.2.injective
    rw [← h, ← hν₂, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    exact congrArg (fun f : D₂ ⟶ M => Finsupp.mapDomain f.1 ν₂) hj'
  calc γ D hD φ (Finsupp.mapDomain ConnectedComponents.mk ν)
      = γ D hD φ (Finsupp.mapDomain ((Mfld.components n).map j)
          (Finsupp.mapDomain ConnectedComponents.mk ν₂)) :=
        congrArg (γ D hD φ) ((congrArg (Finsupp.mapDomain ConnectedComponents.mk) hν₂.symm).trans
          (mapDomain_components_map_mapDomain_mk j ν₂).symm)
    _ = γ D₂ hD₂ (j ≫ φ) (Finsupp.mapDomain ConnectedComponents.mk ν₂) :=
        (hγ D₂ D j φ hD₂ hD _).symm
    _ = γ D₂ hD₂ (j' ≫ κ) (Finsupp.mapDomain ConnectedComponents.mk ν₂) := by rw [hj']
    _ = γ D₁ hD₁ κ (Finsupp.mapDomain ((Mfld.components n).map j')
          (Finsupp.mapDomain ConnectedComponents.mk ν₂)) := hγ D₂ D₁ j' κ hD₂ hD₁ _
    _ = γ D₁ hD₁ κ (Finsupp.mapDomain ConnectedComponents.mk μ) :=
        congrArg (γ D₁ hD₁ κ) ((mapDomain_components_map_mapDomain_mk j' ν₂).trans
          (congrArg (Finsupp.mapDomain ConnectedComponents.mk) hμ))

/-- A compatible family of functions on the disks over `M` gives a function on the finite
configurations of points of `M` labelled by `A`: the value of the family at a labelled
configuration of points of a disk is the value of this function at the image of the
configuration. -/
theorem exists_desc_mapDomain_mk_eq
    (hγ : ∀ (D' D : Mfld.{0} n) (j : D' ⟶ D) (φ : D ⟶ M)
      (hD' : MfldOp.pt D' ∈ (DiskOp.{0} n).obj (op ⦋0⦌))
      (hD : MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌)) (c : ConnectedComponents D' →₀ A),
      γ D' hD' (j ≫ φ) c = γ D hD φ (Finsupp.mapDomain ((Mfld.components n).map j) c)) :
    ∃ Λ : (M →₀ A) → b, ∀ (D : Mfld.{0} n) (hD : MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌))
      (φ : D ⟶ M) (ν : D →₀ A),
      γ D hD φ (Finsupp.mapDomain ConnectedComponents.mk ν) = Λ (Finsupp.mapDomain φ.1 ν) := by
  have key : ∀ ω : M →₀ A, ∃ (D : Mfld.{0} n)
      (hD : MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌)) (κ : D ⟶ M) (μ : D →₀ A),
      IsOpen (Set.range κ.1) ∧ Finsupp.mapDomain κ.1 μ = ω := by
    intro ω
    obtain ⟨D, hD, κ, hκ, hP, -⟩ := M.exists_hom_isOpen_range isOpen_univ
      ω.support.finite_toSet (Set.subset_univ _)
    exact ⟨D, hD, κ, Finsupp.comapDomain κ.1 ω κ.2.injective.injOn, hκ,
      Finsupp.mapDomain_comapDomain κ.1 κ.2.injective ω hP⟩
  choose D₀ hD₀ κ₀ μ₀ hopen heq using key
  exact ⟨fun ω => γ (D₀ ω) (hD₀ ω) (κ₀ ω) (Finsupp.mapDomain ConnectedComponents.mk (μ₀ ω)),
    fun D hD φ ν => desc_mapDomain_mk_eq_of_isOpen_range γ hγ hD φ ν (hD₀ _) (κ₀ _) (μ₀ _)
      (hopen _) (heq _).symm⟩

/-- The function on labelled configurations of points of `M` that a compatible family of
functions on the disks over `M` gives does not change when one labelled point is moved inside
its connected component: nearby points lie in one sheet of an open disk, and a component is
connected. -/
theorem desc_add_single_eq_of_mk_eq (Λ : (M →₀ A) → b)
    (hΛ : ∀ (D : Mfld.{0} n) (hD : MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌)) (φ : D ⟶ M)
      (ν : D →₀ A),
      γ D hD φ (Finsupp.mapDomain ConnectedComponents.mk ν) = Λ (Finsupp.mapDomain φ.1 ν))
    (u : M →₀ A) (a : A) {x y : M}
    (hxy : (ConnectedComponents.mk x : ConnectedComponents M) = ConnectedComponents.mk y) :
    Λ (u + Finsupp.single x a) = Λ (u + Finsupp.single y a) := by
  classical
  have hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ a : A,
      Λ (u + Finsupp.single x a) = Λ (u + Finsupp.single y a) := by
    intro x
    obtain ⟨D, hD, κ, -, hR, N, hN, hNy⟩ := M.exists_hom_isOpen_range_of_notMem
      (R := (u.support : Set M) \ {x}) (u.support.finite_toSet.subset Set.sdiff_subset)
      (fun h => h.2 rfl)
    refine ⟨N, hN, fun y hy a => ?_⟩
    obtain ⟨x', y', hx', hy', hmk⟩ := hNy y hy
    have hsupp : (u.support : Set M) ⊆ Set.range κ.1 := by
      intro z hz
      by_cases hzx : z = x
      · exact ⟨x', hx'.trans hzx.symm⟩
      · exact hR ⟨hz, hzx⟩
    have hμ : Finsupp.mapDomain κ.1 (Finsupp.comapDomain κ.1 u κ.2.injective.injOn) = u :=
      Finsupp.mapDomain_comapDomain κ.1 κ.2.injective u hsupp
    have e1 : ∀ (z : M) (z' : D), κ.1 z' = z → Λ (u + Finsupp.single z a) =
        γ D hD κ (Finsupp.mapDomain ConnectedComponents.mk
          (Finsupp.comapDomain κ.1 u κ.2.injective.injOn) +
            Finsupp.single (ConnectedComponents.mk z') a) := by
      intro z z' hz
      have h1 : Finsupp.mapDomain κ.1 (Finsupp.comapDomain κ.1 u κ.2.injective.injOn +
          Finsupp.single z' a) = u + Finsupp.single z a := by
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, hμ, hz]
      have h2 : Finsupp.mapDomain (ConnectedComponents.mk : D → ConnectedComponents D)
          (Finsupp.comapDomain κ.1 u κ.2.injective.injOn + Finsupp.single z' a) =
          Finsupp.mapDomain ConnectedComponents.mk
            (Finsupp.comapDomain κ.1 u κ.2.injective.injOn) +
              Finsupp.single (ConnectedComponents.mk z') a := by
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
      exact (congrArg Λ h1).symm.trans ((hΛ D hD κ _).symm.trans (congrArg (γ D hD κ) h2))
    rw [e1 x x' hx', e1 y y' hy', hmk]
  have hy : y ∈ connectedComponent x := ConnectedComponents.coe_eq_coe'.1 hxy.symm
  exact (isPreconnected_connectedComponent (x := x)).induction₂'
    (fun p q => ∀ a : A, Λ (u + Finsupp.single p a) = Λ (u + Finsupp.single q a))
    (fun p _ => by
      obtain ⟨N, hN, hNq⟩ := hloc p
      exact Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds hN) fun q hq =>
        ⟨fun a => hNq q hq a, fun a => (hNq q hq a).symm⟩)
    (fun p q r _ _ _ h1 h2 a => (h1 a).trans (h2 a)) mem_connectedComponent hy a

/-- **Finitely supported functions on connected components from disks.**  Let `A` be a
commutative monoid, let `M` be a finitary manifold and let a function `γ D φ` on the finitely
supported functions from the connected components of `D` to `A` be given for every embedding
`φ` in `M` of a finite disjoint union `D` of Euclidean spaces, compatible with the embeddings
between such `D`.  Then there is exactly one function on the finitely supported functions from
the connected components of `M` to `A` that restricts to `γ D φ` along the pushforward by
every `φ`. -/
theorem Mfld.existsUnique_finsupp_connectedComponents_desc (M : Mfld.{0} n) {b : Type}
    (γ : ∀ D : Mfld.{0} n, MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌) → (D ⟶ M) →
      (ConnectedComponents D →₀ A) → b)
    (hγ : ∀ (D' D : Mfld.{0} n) (j : D' ⟶ D) (φ : D ⟶ M)
      (hD' : MfldOp.pt D' ∈ (DiskOp.{0} n).obj (op ⦋0⦌))
      (hD : MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌)) (c : ConnectedComponents D' →₀ A),
      γ D' hD' (j ≫ φ) c = γ D hD φ (Finsupp.mapDomain ((Mfld.components n).map j) c)) :
    ∃! f : (ConnectedComponents M →₀ A) → b, ∀ (D : Mfld.{0} n)
      (hD : MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌)) (φ : D ⟶ M)
      (c : ConnectedComponents D →₀ A),
      f (Finsupp.mapDomain ((Mfld.components n).map φ) c) = γ D hD φ c := by
  obtain ⟨Λ, hΛ⟩ := exists_desc_mapDomain_mk_eq γ hγ
  have hsurj : ∀ N : Mfld.{0} n,
      Function.Surjective (ConnectedComponents.mk : N → ConnectedComponents N) :=
    fun N => ConnectedComponents.surjective_coe
  have hσ : ∀ (N : Mfld.{0} n) (c : ConnectedComponents N →₀ A),
      Finsupp.mapDomain (ConnectedComponents.mk : N → ConnectedComponents N)
        (Finsupp.mapDomain (Function.surjInv (hsurj N)) c) = c := by
    intro N c
    have h1 : (ConnectedComponents.mk : N → ConnectedComponents N) ∘
        Function.surjInv (hsurj N) = id := funext fun c => Function.surjInv_eq (hsurj N) c
    exact Finsupp.mapDomain_comp.symm.trans
      ((congrArg (fun f => Finsupp.mapDomain f c) h1).trans Finsupp.mapDomain_id)
  have hker : ∀ ω ω' : M →₀ A,
      Finsupp.mapDomain (ConnectedComponents.mk : M → ConnectedComponents M) ω =
        Finsupp.mapDomain ConnectedComponents.mk ω' → Λ ω = Λ ω' := fun ω ω' h =>
    finsupp_apply_eq_of_mapDomain_eq ConnectedComponents.mk (hsurj M) Λ
      (fun u a p q hpq => desc_add_single_eq_of_mk_eq γ Λ hΛ u a hpq) h
  refine ⟨fun x => Λ (Finsupp.mapDomain (Function.surjInv (hsurj M)) x), fun D hD φ c => ?_,
    fun f hf => ?_⟩
  · have h1 : γ D hD φ c =
        Λ (Finsupp.mapDomain φ.1 (Finsupp.mapDomain (Function.surjInv (hsurj D)) c)) :=
      (congrArg (γ D hD φ) (hσ D c).symm).trans (hΛ D hD φ _)
    rw [h1]
    refine hker _ _ ((hσ M _).trans ?_)
    exact (congrArg (Finsupp.mapDomain ((Mfld.components n).map φ)) (hσ D c).symm).trans
      (mapDomain_components_map_mapDomain_mk φ _)
  · funext x
    obtain ⟨D, hD, κ, -, hP, -⟩ := M.exists_hom_isOpen_range isOpen_univ
      (Finsupp.mapDomain (Function.surjInv (hsurj M)) x).support.finite_toSet
      (Set.subset_univ _)
    have hμ := Finsupp.mapDomain_comapDomain κ.1 κ.2.injective
      (Finsupp.mapDomain (Function.surjInv (hsurj M)) x) hP
    have h1 : Finsupp.mapDomain ((Mfld.components n).map κ)
        (Finsupp.mapDomain ConnectedComponents.mk (Finsupp.comapDomain κ.1
          (Finsupp.mapDomain (Function.surjInv (hsurj M)) x) κ.2.injective.injOn)) = x :=
      (mapDomain_components_map_mapDomain_mk κ _).trans
        ((congrArg (Finsupp.mapDomain ConnectedComponents.mk) hμ).trans (hσ M x))
    exact (congrArg f h1).symm.trans ((hf D hD κ _).trans
      ((hΛ D hD κ _).trans (congrArg Λ hμ)))

end Desc

/-- The map `M ↦ (π₀ M →₀ A)` of a commutative monoid `A`, with values in sets with the
cartesian product, is a left Kan extension of its restriction to disks: the set of finitely
supported functions from the connected components of a finitary manifold `M` to `A` is the
colimit of the sets of finitely supported functions on the components of the finite disjoint
unions of Euclidean spaces embedded in `M`. -/
theorem leftKanExtendedFromDisks_components_free (n : ℕ) (A : Type) [AddCommMonoid A] :
    LeftKanExtendedFromDisks n TypeProd.proj
      (MfldOp.components n ≫ nerveMap (TypeProd.free A)) := by
  refine leftKanExtendedFromDisks_of_existsUnique_desc TypeProd.proj TypeProd.underlyingIso _
    (isSymMonFunctor_components_comp_nerveMap_free n A).1
    (Mfld.components n ⋙ finsuppFunctor A) ?_ fun M b γ hγ =>
      Mfld.existsUnique_finsupp_connectedComponents_desc M γ hγ
  rw [← Category.assoc, MfldOp.ofNerve_comp_components, TypeProd.underlyingIso_hom_ι]
  change nerveMap ((Mfld.components n ⋙ TypeFam.single) ⋙ TypeProd.free A) =
    nerveMap ((Mfld.components n ⋙ finsuppFunctor A) ⋙ TypeProd.single)
  rw [Functor.assoc, single_comp_free A]
  rfl

/-- **The factorization homology of a commutative monoid.**  With values in sets with the
cartesian product, a vertex is a colimit of the diagram of the disks over a finitary manifold
`M`, for the disk algebra `D ↦ (π₀ D →₀ A)` of a commutative monoid `A`, exactly when it is a
one-member family whose member is in bijection with the set of finitely supported functions
from the connected components of `M` to `A`: one copy of `A` for each component of `M`. -/
theorem isDiskColimit_components_free_iff (n : ℕ) (A : Type) [AddCommMonoid A] (M : Mfld.{0} n)
    (x : (nerve TypeProd) _⦋0⦌) :
    IsFactorizationHomology.IsDiskColimit n TypeProd.proj
        ((DiskOp.{0} n).ι ≫ MfldOp.components n ≫ nerveMap (TypeProd.free A)) M x ↔
      ∃ T : Type, x = nerveEquiv.symm (TypeProd.single.obj T) ∧
        Nonempty (T ≃ (ConnectedComponents M →₀ A)) :=
  isDiskColimit_iff_of_leftKanExtendedFromDisks TypeProd.proj TypeProd.underlyingIso _
    (leftKanExtendedFromDisks_components_free n A) M (ConnectedComponents M →₀ A)
    (components_comp_nerveMap_free_app_pt n A M) x

end FactorizationHomology
