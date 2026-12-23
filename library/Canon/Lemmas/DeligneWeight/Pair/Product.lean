/-
Hodge filtrations on disjoint unions.
-/
import Canon.Lemmas.DeligneWeight.Comparison.Product
import Canon.Lemmas.DeligneWeight.Pair.Hodge

/-!
# Hodge filtrations on disjoint unions

Decreasing filtrations of complexes with local conditions on the parts of a disjoint union give one
of their product.  What is needed for a Hodge filtration holds for the product if it holds for the
parts.

## Main definitions

* `FurtherNotions.DeligneWeight.LocalComplex.LocalFiltration.product j Q`: the product of filtrations.

## Main results

* `FurtherNotions.DeligneWeight.LocalComplex.LocalFiltration.isLocalQuasiIso_mapStep_product`
* `FurtherNotions.DeligneWeight.LocalComplex.LocalFiltration.isFine_step_product`
* `FurtherNotions.DeligneWeight.LocalComplex.LocalFiltration.hodgeAt_globalComplex_product`
-/

open Topology Set

namespace FurtherNotions.DeligneWeight

universe u u' v v' w

namespace FilteredComplex

variable {ι : Type w} {K : FilteredComplex.{v}} {L : ι → FilteredComplex.{v'}}
  (π : ∀ i, Hom K (L i)) {n m l : ℤ}

/-- In a product of complexes an element is a coboundary if its components are. -/
theorem mem_coboundaries_iff_forall
    (hw : ∀ {n m x}, x ∈ K.weight n m ↔ ∀ i, π i x ∈ (L i).weight n m)
    (hs : ∀ y : ∀ i, L i, ∃ x, ∀ i, π i x = y i) {x : K} :
    x ∈ K.coboundaries n m l ↔ ∀ i, π i x ∈ (L i).coboundaries n m l := by
  refine ⟨fun h i => (π i).map_mem_coboundaries h, fun h => ?_⟩
  choose y hy hxy using fun i => mem_coboundaries.1 (h i)
  obtain ⟨z, hz⟩ := hs y
  refine mem_coboundaries.2 ⟨z, hw.2 fun i => by rw [hz]; exact hy i, hw.2 fun i => ?_⟩
  rw [map_sub, (π i).map_d, hz]
  exact hxy i

/-- A product of complexes with Hodge filtrations has one. -/
theorem HodgeAt.of_proj (hw : ∀ {n m x}, x ∈ K.weight n m ↔ ∀ i, π i x ∈ (L i).weight n m)
    (hs : ∀ y : ∀ i, L i, ∃ x, ∀ i, π i x = y i) {F : ℤ → AddSubgroup K}
    {G : ∀ i, ℤ → AddSubgroup (L i)} (hF : ∀ {a x}, x ∈ F a ↔ ∀ i, π i x ∈ G i a)
    {R : ℤ → AddSubgroup (K × K)} {S : ∀ i, ℤ → AddSubgroup (L i × L i)}
    (hR : ∀ {n x y}, (x, y) ∈ R n ↔ ∀ i, (π i x, π i y) ∈ S i n)
    (h : ∀ i, (L i).HodgeAt (G i) (S i) m) : K.HodgeAt F R m where
  exists_d_eq {a n x} hx hx' := by
    choose y hy hxy using fun i =>
      (h i).exists_d_eq (hF.1 hx i) ((mem_coboundaries_iff_forall π hw hs).1 hx' i)
    obtain ⟨z, hz⟩ := hs y
    refine ⟨z, ⟨hF.2 fun i => by rw [hz]; exact (hy i).1, hw.2 fun i => by rw [hz]; exact (hy i).2⟩,
      hw.2 fun i => ?_⟩
    rw [map_sub, (π i).map_d, hz]
    exact hxy i
  exists_rel {a b n x} hab hx := by
    choose y hy z hz hyz using fun i => (h i).exists_rel hab ((π i).map_mem_cocycles hx)
    obtain ⟨y', hy'⟩ := hs y
    obtain ⟨z', hz'⟩ := hs z
    have hc {u : K} {v : ∀ i, L i} (huv : ∀ i, π i u = v i)
        (hv : ∀ i, v i ∈ (L i).cocycles n m (m - 1)) : u ∈ K.cocycles n m (m - 1) :=
      ⟨hw.2 fun i => by rw [huv]; exact (hv i).1, hw.2 fun i => by
        rw [(π i).map_d, huv]
        exact (hv i).2⟩
    refine ⟨y', ⟨hF.2 fun i => by rw [hy']; exact (hy i).1, hc hy' fun i => (hy i).2⟩,
      z', ⟨hF.2 fun i => by rw [hz']; exact (hz i).1, hc hz' fun i => (hz i).2⟩, hR.2 fun i => ?_⟩
    rw [map_sub, hy', hz']
    exact hyz i
  mem_coboundaries_of_rel hab hx hy hxy := (mem_coboundaries_iff_forall π hw hs).2 fun i =>
    (h i).mem_coboundaries_of_rel hab ⟨hF.1 hx.1 i, (π i).map_mem_cocycles hx.2⟩
      ⟨hF.1 hy.1 i, (π i).map_mem_cocycles hy.2⟩ (hR.1 hxy i)

end FilteredComplex

namespace LocalComplex.LocalFiltration

variable {X : Type u} {ι : Type w} {Y : ι → Type u'} (j : ∀ i, Y i → X)
  {F : ∀ i, LocalComplex.{u', v} (Y i)} {G : ∀ i, LocalComplex.{u', v'} (Y i)}
  {Q : ∀ i, (F i).LocalFiltration} {R : ∀ i, (G i).LocalFiltration} {φ : ∀ i, (F i).Hom (G i)}

/-- The **product** of filtrations by local conditions. -/
def product (Q : ∀ i, (F i).LocalFiltration) : (LocalComplex.product j F).LocalFiltration where
  Q a V :=
    { carrier := {x | ∀ i, x i ∈ (Q i).Q a (j i ⁻¹' V)}
      zero_mem' := fun _ => zero_mem _
      add_mem' := fun hx hy i => add_mem (hx i) (hy i)
      neg_mem' := fun hx i => neg_mem (hx i) }
  antitone_Q V _ _ h _ hx i := (Q i).antitone_Q (j i ⁻¹' V) h (hx i)
  Q_zero _ := top_unique fun _ _ i => ((Q i).Q_zero _).ge (AddSubgroup.mem_top _)
  anti h _ hx i := (Q i).anti (preimage_mono h) (hx i)
  d_mem hx i := (Q i).d_mem (hx i)

theorem map_mem_product (hφ : ∀ i {a V x}, x ∈ (Q i).Q a V → (φ i).f x ∈ (R i).Q a V)
    {a : ℤ} {V : Set X} {x : ∀ i, (F i).A} (hx : x ∈ (product j Q).Q a V) :
    (Hom.product j φ).f x ∈ (product j R).Q a V :=
  fun i => hφ i (hx i)

/-- The conditions on a Hodge filtration hold for the global elements of the product if they hold
for those of the parts. -/
theorem hodgeAt_globalComplex_product {c : ∀ i, (F i).Hom (F i)} {m : ℤ}
    (h : ∀ i, (F i).globalComplex.HodgeAt (fun a => (Q i).Q a univ)
      (fun n => FilteredComplex.SpectralEquiv.graph (c i).globalHom n m) m) :
    (LocalComplex.product j F).globalComplex.HodgeAt (fun a => (product j Q).Q a univ)
      (fun n => FilteredComplex.SpectralEquiv.graph (Hom.product j c).globalHom n m) m := by
  let π (i) : FilteredComplex.Hom (LocalComplex.product j F).globalComplex (F i).globalComplex :=
    { toFun := Pi.evalAddMonoidHom _ i
      map_d' := fun _ => rfl
      map_mem' := fun hx => hx i }
  have hs (y : ∀ i, (F i).globalComplex) : ∃ x : (LocalComplex.product j F).globalComplex,
      ∀ i, π i x = y i := ⟨y, fun _ => rfl⟩
  refine FilteredComplex.HodgeAt.of_proj π Iff.rfl hs Iff.rfl (fun {n x y} => ?_) h
  exact (and_congr forall_and.symm (FilteredComplex.mem_coboundaries_iff_forall π Iff.rfl hs)).trans
    forall_and.symm

variable {j} [TopologicalSpace X] [∀ i, TopologicalSpace (Y i)]

/-- If the maps of the parts are local quasi-isomorphisms between the steps of the filtrations, so
is their product. -/
theorem isLocalQuasiIso_mapStep_product (hj : IsOpenEmbedding fun y : Σ i, Y i => j y.1 y.2)
    (hs : ∀ x, ∃ i y, j i y = x) {hφ : ∀ i {a V x}, x ∈ (Q i).Q a V → (φ i).f x ∈ (R i).Q a V}
    {m : ℤ} (h : ∀ i a, (mapStep (hφ i) a).IsLocalQuasiIso m) (a : ℤ) :
    (mapStep (Q := product j Q) (R := product j R) (map_mem_product j hφ) a).IsLocalQuasiIso m := by
  classical
  refine IsPointwiseExact.of_proj hj hs
    (K := (mapStep (Q := product j Q) (R := product j R) (map_mem_product j hφ) a).cone)
    (L := fun i => (mapStep (hφ i) a).cone)
    (fun i => (Pi.evalAddMonoidHom _ i).prodMap (Pi.evalAddMonoidHom _ i)) (fun _ _ => rfl)
    ⟨fun hx i => ⟨⟨hx.1.1 i, hx.1.2 i⟩, hx.2.1 i, hx.2.2 i⟩, fun hx =>
      ⟨⟨fun i => (hx i).1.1, fun i => (hx i).1.2⟩, fun i => (hx i).2.1, fun i => (hx i).2.2⟩⟩
    (fun i c => ⟨(Pi.single i c.1, Pi.single i c.2), ?_, fun i' hi' => ?_⟩) fun i => h i a
  · exact Prod.ext (Pi.single_eq_same (M := fun i => (F i).A) i c.1)
      (Pi.single_eq_same (M := fun i => (G i).A) i c.2)
  · exact Prod.ext (Pi.single_eq_of_ne (M := fun i => (F i).A) hi' c.1)
      (Pi.single_eq_of_ne (M := fun i => (G i).A) hi' c.2)

/-- If the steps of the filtrations of the parts are fine, so are those of the product. -/
theorem isFine_step_product (hj : ∀ i, Continuous (j i)) (h : ∀ i a, ((Q i).step a).IsFine)
    (a : ℤ) : ((product j Q).step a).IsFine := by
  intro N hN
  obtain ⟨s, hs, hsP⟩ := isFine_product hj (fun i => h i a) N hN
  exact ⟨s, hs, fun V hV n m x hx =>
    have := hsP V hV n m x fun y i => ⟨(hx y).1 i, (hx y).2 i⟩
    ⟨fun i => (this i).1, fun i => (this i).2⟩⟩

end LocalComplex.LocalFiltration

end FurtherNotions.DeligneWeight
