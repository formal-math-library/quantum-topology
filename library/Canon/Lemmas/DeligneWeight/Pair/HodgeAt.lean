/-
Opposed filtrations on one graded piece of a complex, and how they are carried along maps.
-/
import Canon.Lemmas.DeligneWeight.Algebra.Hodge

/-!
# Hodge filtrations on one graded piece

The conditions on a Hodge filtration concern one graded piece of the weight filtration at a time.
Along a map that is bijective on the cohomology of this piece, also of each step of the Hodge
filtrations, they are carried in both directions.

## Main definitions

* `FurtherNotions.DeligneWeight.FilteredComplex.HodgeAt K F R m`: the conditions on the filtration `F`
  in the weight `m`, for a conjugation `R` of the cohomology of this graded piece.
* `FurtherNotions.DeligneWeight.FilteredComplex.Hom.FilteredBijective f F G m`: the map `f` is bijective
  on the cohomology of the steps of the filtrations `F` and `G` in the weight `m`.
* `FurtherNotions.DeligneWeight.FilteredComplex.HodgeFiltration.ofHodgeAt`: the conditions for all
  weights give a Hodge filtration.

## Main results

* `FurtherNotions.DeligneWeight.FilteredComplex.HodgeAt.map` and
  `FurtherNotions.DeligneWeight.FilteredComplex.HodgeAt.comap`
-/

namespace FurtherNotions.DeligneWeight.FilteredComplex

universe u v

variable {K : FilteredComplex.{u}} {L : FilteredComplex.{v}} {m : ℤ}

/-- The **conditions on a Hodge filtration in the weight `m`**: the differential of this graded
piece is strict for `F`, and on its cohomology of degree `n` the filtration `F` and its conjugate
are opposed of weight `n + m`.  The classes of `x` and `y` are conjugate when `(x, y)` is in
`R n`. -/
structure HodgeAt (K : FilteredComplex.{u}) (F : ℤ → AddSubgroup K) (R : ℤ → AddSubgroup (K × K))
    (m : ℤ) : Prop where
  exists_d_eq : ∀ {a n x}, x ∈ F a → x ∈ K.coboundaries (n + 1) m (m - 1) →
    ∃ y ∈ F a ⊓ K.weight n m, x - K.d y ∈ K.weight (n + 1) (m - 1)
  exists_rel : ∀ {a b n x}, a + b = n + m + 1 → x ∈ K.cocycles n m (m - 1) →
    ∃ y ∈ F a ⊓ K.cocycles n m (m - 1), ∃ z ∈ F b ⊓ K.cocycles n m (m - 1), (x - y, z) ∈ R n
  mem_coboundaries_of_rel : ∀ {a b n x y}, a + b = n + m + 1 → x ∈ F a ⊓ K.cocycles n m (m - 1) →
    y ∈ F b ⊓ K.cocycles n m (m - 1) → (x, y) ∈ R n → x ∈ K.coboundaries n m (m - 1)

/-- The map `f` is **bijective on the cohomology of the steps** of the filtrations `F` and `G`, in
the weight `m`. -/
structure Hom.FilteredBijective (f : Hom K L) (F : ℤ → AddSubgroup K) (G : ℤ → AddSubgroup L)
    (m : ℤ) : Prop where
  map_mem : ∀ {a x}, x ∈ F a → f x ∈ G a
  exists_d_eq : ∀ {a n x}, x ∈ F a → x ∈ K.cocycles n m (m - 1) →
    (∃ y ∈ G a ⊓ L.weight (n - 1) m, f x - L.d y ∈ L.weight n (m - 1)) →
    ∃ y ∈ F a ⊓ K.weight (n - 1) m, x - K.d y ∈ K.weight n (m - 1)
  exists_lift : ∀ {a n y}, y ∈ G a → y ∈ L.cocycles n m (m - 1) →
    ∃ x ∈ F a ⊓ K.cocycles n m (m - 1), ∃ z ∈ G a ⊓ L.weight (n - 1) m,
      y - f x - L.d z ∈ L.weight n (m - 1)

/-- If a step of both filtrations is the whole complex, the map is bijective on the cohomology of
this graded piece. -/
theorem Hom.FilteredBijective.bijectiveBetween {f : Hom K L} {F : ℤ → AddSubgroup K}
    {G : ℤ → AddSubgroup L} (h : f.FilteredBijective F G m) {a : ℤ} (hF : F a = ⊤) (hG : G a = ⊤) :
    f.BijectiveBetween (m - 1) m where
  mem_coboundaries n x hx hfx := by
    obtain ⟨y, hy, hxy⟩ := mem_coboundaries.1 hfx
    obtain ⟨z, hz, hxz⟩ := h.exists_d_eq (a := a) (hF ▸ AddSubgroup.mem_top x) hx
      ⟨y, ⟨hG ▸ AddSubgroup.mem_top y, hy⟩, hxy⟩
    exact mem_coboundaries.2 ⟨z, hz.2, hxz⟩
  exists_lift n y hy := by
    obtain ⟨x, hx, z, hz, hxy⟩ := h.exists_lift (a := a) (hG ▸ AddSubgroup.mem_top y) hy
    exact ⟨x, hx.2, mem_coboundaries.2 ⟨z, hz.2, hxy⟩⟩

namespace HodgeAt

variable {f : Hom K L} {F : ℤ → AddSubgroup K} {G : ℤ → AddSubgroup L}
  {R : ℤ → AddSubgroup (K × K)} {S : ℤ → AddSubgroup (L × L)}

/-- The conditions hold if the graded piece is zero. -/
theorem of_weight_le (h : ∀ n, K.weight n m ≤ K.weight n (m - 1))
    (hR : ∀ {n x y}, x ∈ K.coboundaries n m (m - 1) → y ∈ K.coboundaries n m (m - 1) →
      (x, y) ∈ R n) : K.HodgeAt F R m where
  exists_d_eq _ hx := ⟨0, zero_mem _, by
    simpa using h _ (coboundaries_le_cocycles (by omega) hx).1⟩
  exists_rel _ hx := ⟨0, zero_mem _, 0, zero_mem _, by
    simpa using hR (mem_coboundaries_of_weight (h _ hx.1)) (zero_mem _)⟩
  mem_coboundaries_of_rel _ hx _ _ := mem_coboundaries_of_weight (h _ hx.2.1)

/-- The conditions are carried forward along a map that is bijective on the cohomology of the steps
of the filtrations. -/
theorem map (hK : K.HodgeAt F R m) (hf : f.BijectiveBetween (m - 1) m)
    (hF : f.FilteredBijective F G m)
    (hS : ∀ {n x y}, x ∈ L.coboundaries n m (m - 1) → y ∈ L.coboundaries n m (m - 1) →
      (x, y) ∈ S n)
    (hR : ∀ {n x y}, x ∈ K.cocycles n m (m - 1) → y ∈ K.cocycles n m (m - 1) →
      ((x, y) ∈ R n ↔ (f x, f y) ∈ S n)) : L.HodgeAt G S m where
  exists_d_eq {a n x} hx hx' := by
    obtain ⟨x₀, hx₀, z, hz, h⟩ := hF.exists_lift hx (coboundaries_le_cocycles (by omega) hx')
    rw [add_sub_cancel_right] at hz
    obtain ⟨y₀, hy₀, h₀⟩ := hK.exists_d_eq hx₀.1 <| hf.mem_coboundaries _ _ hx₀.2 <| by
      have := sub_mem hx' (add_mem (d_mem_coboundaries (l := m - 1) hz.2)
        (mem_coboundaries_of_weight h))
      rwa [add_sub_cancel, sub_sub_cancel] at this
    refine ⟨f y₀ + z, ⟨add_mem (hF.map_mem hy₀.1) hz.1, add_mem (f.map_mem hy₀.2) hz.2⟩, ?_⟩
    have := add_mem h (f.map_mem h₀)
    rw [map_sub, f.map_d] at this
    convert this using 1
    rw [map_add]
    abel
  exists_rel {a b n x} hab hx := by
    obtain ⟨x₀, hx₀, h⟩ := hf.exists_lift _ _ hx
    obtain ⟨y, hy, z, hz, hyz⟩ := hK.exists_rel hab hx₀
    refine ⟨f y, ⟨hF.map_mem hy.1, f.map_mem_cocycles hy.2⟩, f z,
      ⟨hF.map_mem hz.1, f.map_mem_cocycles hz.2⟩, ?_⟩
    have := add_mem (hS h (zero_mem _)) ((hR (sub_mem hx₀ hy.2) hz.2).1 hyz)
    simpa using this
  mem_coboundaries_of_rel {a b n x y} hab hx hy hxy := by
    obtain ⟨x₀, hx₀, z, hz, h⟩ := hF.exists_lift hx.1 hx.2
    obtain ⟨y₀, hy₀, z', hz', h'⟩ := hF.exists_lift hy.1 hy.2
    have hx' : x - f x₀ ∈ L.coboundaries n m (m - 1) := mem_coboundaries.2 ⟨z, hz.2, h⟩
    have hy' : y - f y₀ ∈ L.coboundaries n m (m - 1) := mem_coboundaries.2 ⟨z', hz'.2, h'⟩
    have h0 : (f x₀, f y₀) ∈ S n := by
      have := sub_mem hxy (hS hx' hy')
      simpa using this
    have := f.map_mem_coboundaries
      (hK.mem_coboundaries_of_rel hab hx₀ hy₀ ((hR hx₀.2 hy₀.2).2 h0))
    simpa using add_mem hx' this

/-- The conditions are carried back along a map that is bijective on the cohomology of the steps of
the filtrations. -/
theorem comap (hL : L.HodgeAt G S m) (hf : f.BijectiveBetween (m - 1) m)
    (hF : f.FilteredBijective F G m)
    (hS : ∀ {n x y}, x ∈ L.coboundaries n m (m - 1) → y ∈ L.coboundaries n m (m - 1) →
      (x, y) ∈ S n)
    (hR : ∀ {n x y}, x ∈ K.cocycles n m (m - 1) → y ∈ K.cocycles n m (m - 1) →
      ((x, y) ∈ R n ↔ (f x, f y) ∈ S n)) : K.HodgeAt F R m where
  exists_d_eq {a n x} hx hx' := by
    have := hF.exists_d_eq hx (coboundaries_le_cocycles (by omega) hx') <| by
      rw [add_sub_cancel_right]
      exact hL.exists_d_eq (hF.map_mem hx) (f.map_mem_coboundaries hx')
    rwa [add_sub_cancel_right] at this
  exists_rel {a b n x} hab hx := by
    obtain ⟨y, hy, z, hz, hyz⟩ := hL.exists_rel hab (f.map_mem_cocycles hx)
    obtain ⟨y₀, hy₀, u, hu, h⟩ := hF.exists_lift hy.1 hy.2
    obtain ⟨z₀, hz₀, u', hu', h'⟩ := hF.exists_lift hz.1 hz.2
    refine ⟨y₀, hy₀, z₀, hz₀, (hR (sub_mem hx hy₀.2) hz₀.2).2 ?_⟩
    have hy' : y - f y₀ ∈ L.coboundaries n m (m - 1) := mem_coboundaries.2 ⟨u, hu.2, h⟩
    have hz' : z - f z₀ ∈ L.coboundaries n m (m - 1) := mem_coboundaries.2 ⟨u', hu'.2, h'⟩
    have := add_mem hyz (hS hy' (neg_mem hz'))
    simpa using this
  mem_coboundaries_of_rel {a b n x y} hab hx hy hxy :=
    hf.mem_coboundaries _ _ hx.2 <| hL.mem_coboundaries_of_rel hab
      ⟨hF.map_mem hx.1, f.map_mem_cocycles hx.2⟩ ⟨hF.map_mem hy.1, f.map_mem_cocycles hy.2⟩
      ((hR hx.2 hy.2).1 hxy)

end HodgeAt

/-- A filtration that satisfies the conditions in all weights is a Hodge filtration. -/
def HodgeFiltration.ofHodgeAt {S : SpectralEquiv L L} (F : ℤ → AddSubgroup L) (hF : Antitone F)
    (hd : ∀ {a x}, x ∈ F a → L.d x ∈ F a) (hw : ∀ n m, ∃ a, L.weight n m ≤ F a)
    (h : ∀ m, L.HodgeAt F (fun n => S.rel n m) m) : HodgeFiltration S where
  F := F
  antitone_F := hF
  d_mem_F := hd
  exists_weight_le := hw
  exists_d_eq hx hx' := (h _).exists_d_eq hx hx'
  exists_rel hab hx := (h _).exists_rel hab hx
  mem_coboundaries_of_rel hab hx hy hxy := (h _).mem_coboundaries_of_rel hab hx hy hxy

end FurtherNotions.DeligneWeight.FilteredComplex
