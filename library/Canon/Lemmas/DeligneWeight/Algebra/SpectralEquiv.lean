/-
Isomorphisms of the spectral sequences of complexes with weight filtrations.
-/
import Canon.Lemmas.DeligneWeight.Algebra.FilteredComplex

/-!
# Isomorphisms of weight spectral sequences

Two complexes with weight filtrations that are joined by quasi-isomorphisms, in whatever direction,
have the same weight spectral sequence.  An isomorphism of the spectral sequences is given here by
an additive relation between the elements of the two complexes.  Nothing has to be inverted, and the
pages of the spectral sequences are not needed.

## Main definitions

* `FurtherNotions.DeligneWeight.FilteredComplex.SpectralEquiv K L`: the isomorphisms from the spectral
  sequence of `K` to that of `L`, with
  `FurtherNotions.DeligneWeight.FilteredComplex.SpectralEquiv.symm`,
  `FurtherNotions.DeligneWeight.FilteredComplex.SpectralEquiv.trans` and
  `FurtherNotions.DeligneWeight.FilteredComplex.SpectralEquiv.ofHom`.
* `FurtherNotions.DeligneWeight.FilteredComplex.IsDegenerate K`: the spectral sequence of `K`
  degenerates at the second page.

## Main results

* `FurtherNotions.DeligneWeight.FilteredComplex.SpectralEquiv.isDegenerate`: isomorphic spectral
  sequences degenerate together.
-/

namespace FurtherNotions.DeligneWeight.FilteredComplex

universe u v w

variable {K : FilteredComplex.{u}} {L : FilteredComplex.{v}} {M : FilteredComplex.{w}}
  {n m l : ℤ}

variable (K L) in
/-- An **isomorphism of the weight spectral sequences** of `K` and `L`: an additive relation between
the elements that represent classes of the graded pieces.  It is a bijection of the classes, and an
element whose differential drops by some weights corresponds to an element of the same kind, with
the corresponding differential. -/
structure SpectralEquiv where
  /-- The pairs of elements of degree `n` whose classes of weight `m` correspond to each other. -/
  rel : ℤ → ℤ → AddSubgroup (K × L)
  mem_rel : ∀ {n m x y}, x ∈ K.coboundaries n m (m - 1) → y ∈ L.coboundaries n m (m - 1) →
    (x, y) ∈ rel n m
  mem_coboundaries_iff : ∀ {n m x y}, (x, y) ∈ rel n m →
    (x ∈ K.coboundaries n m (m - 1) ↔ y ∈ L.coboundaries n m (m - 1))
  exists_right : ∀ {n m l x}, l < m → x ∈ K.cocycles n m l →
    ∃ y ∈ L.cocycles n m l, (x, y) ∈ rel n m ∧ (K.d x, L.d y) ∈ rel (n + 1) l
  exists_left : ∀ {n m l y}, l < m → y ∈ L.cocycles n m l →
    ∃ x ∈ K.cocycles n m l, (x, y) ∈ rel n m ∧ (K.d x, L.d y) ∈ rel (n + 1) l

namespace SpectralEquiv

/-- The inverse isomorphism. -/
def symm (S : SpectralEquiv K L) : SpectralEquiv L K where
  rel n m := (S.rel n m).comap (AddEquiv.prodComm : L × K ≃+ K × L).toAddMonoidHom
  mem_rel hx hy := S.mem_rel hy hx
  mem_coboundaries_iff h := (S.mem_coboundaries_iff h).symm
  exists_right h hy := S.exists_left h hy
  exists_left h hx := S.exists_right h hx

/-- The composite of two isomorphisms. -/
def trans (S : SpectralEquiv K L) (T : SpectralEquiv L M) : SpectralEquiv K M where
  rel n m :=
    { carrier := {p | ∃ y, (p.1, y) ∈ S.rel n m ∧ (y, p.2) ∈ T.rel n m}
      zero_mem' := ⟨0, zero_mem _, zero_mem _⟩
      add_mem' := fun ⟨y, h, h'⟩ ⟨z, k, k'⟩ => ⟨y + z, add_mem h k, add_mem h' k'⟩
      neg_mem' := fun ⟨y, h, h'⟩ => ⟨-y, neg_mem h, neg_mem h'⟩ }
  mem_rel hx hz := ⟨0, S.mem_rel hx (zero_mem _), T.mem_rel (zero_mem _) hz⟩
  mem_coboundaries_iff := fun ⟨_, h, h'⟩ =>
    (S.mem_coboundaries_iff h).trans (T.mem_coboundaries_iff h')
  exists_right h hx := by
    obtain ⟨y, hy, h₁, h₂⟩ := S.exists_right h hx
    obtain ⟨z, hz, h₃, h₄⟩ := T.exists_right h hy
    exact ⟨z, hz, ⟨y, h₁, h₃⟩, _, h₂, h₄⟩
  exists_left h hz := by
    obtain ⟨y, hy, h₁, h₂⟩ := T.exists_left h hz
    obtain ⟨x, hx, h₃, h₄⟩ := S.exists_left h hy
    exact ⟨x, hx, ⟨y, h₃, h₁⟩, _, h₄, h₂⟩

/-- The pairs of cocycles of a graded piece that a map of complexes takes to each other, up to
coboundaries. -/
def graph (f : Hom K L) (n m : ℤ) : AddSubgroup (K × L) :=
  (K.cocycles n m (m - 1)).comap (AddMonoidHom.fst K L) ⊓ (L.coboundaries n m (m - 1)).comap
    (AddMonoidHom.snd K L - f.toFun.comp (AddMonoidHom.fst K L))

/-- The definition of the graph. -/
theorem mem_graph {f : Hom K L} {x : K} {y : L} : (x, y) ∈ graph f n m ↔
    x ∈ K.cocycles n m (m - 1) ∧ y - f x ∈ L.coboundaries n m (m - 1) := Iff.rfl

/-- A quasi-isomorphism gives an isomorphism of the spectral sequences. -/
def ofHom (f : Hom K L) (hf : f.IsQuasiIso) : SpectralEquiv K L where
  rel := graph f
  mem_rel hx hy := mem_graph.2
    ⟨coboundaries_le_cocycles (by omega) hx, sub_mem hy (f.map_mem_coboundaries hx)⟩
  mem_coboundaries_iff h := by
    obtain ⟨hx, h⟩ := mem_graph.1 h
    exact ⟨fun hx' => by simpa using add_mem h (f.map_mem_coboundaries hx'),
      fun hy => (hf _).mem_coboundaries _ _ hx (by simpa using sub_mem hy h)⟩
  exists_right h hx := ⟨f _, f.map_mem_cocycles hx,
    mem_graph.2 ⟨cocycles_mono le_rfl (by omega) hx, by simp⟩,
    mem_graph.2 ⟨d_mem_cocycles hx.2, by simp [f.map_d]⟩⟩
  exists_left {n m l y} h hy := by
    obtain ⟨x, hx, hxy⟩ := (hf.bijectiveBetween h.le).exists_lift n y hy
    obtain ⟨z, hz, h'⟩ := mem_coboundaries.1 hxy
    refine ⟨x, hx, mem_graph.2 ⟨cocycles_mono le_rfl (by omega) hx,
      mem_coboundaries.2 ⟨z, hz, weight_le (by omega) h'⟩⟩, mem_graph.2 ⟨d_mem_cocycles hx.2, ?_⟩⟩
    have := d_mem_coboundaries (l := l - 1) h'
    rwa [map_sub, map_sub, L.d_d, sub_zero, ← f.map_d] at this

end SpectralEquiv

variable (K) in
/-- The elements of degree `n + 1` that up to weight `l - 1` are differentials of elements of weight
at most `l + 1`: they represent zero on the second page. -/
def secondCoboundaries (n l : ℤ) : AddSubgroup K :=
  K.weight (n + 1) (l - 1) ⊔ (K.cocycles n (l + 1) l).map K.d

/-- An element represents zero on the second page if up to weight `l - 1` it is a differential of an
element of weight at most `l + 1`. -/
theorem mem_secondCoboundaries {x : K} : x ∈ K.secondCoboundaries n l ↔
    ∃ y ∈ K.cocycles n (l + 1) l, x - K.d y ∈ K.weight (n + 1) (l - 1) := by
  rw [secondCoboundaries, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨y, hy, -, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, by rwa [add_sub_cancel_right]⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨_, h, _, ⟨y, hy, rfl⟩, sub_add_cancel _ _⟩

/-- The differentials of the elements one step above represent zero on the second page. -/
theorem d_mem_secondCoboundaries {x : K} (hx : x ∈ K.cocycles n (l + 1) l) :
    K.d x ∈ K.secondCoboundaries n l :=
  AddSubgroup.mem_sup_right ⟨x, hx, rfl⟩

/-- What represents zero on the first page represents zero on the second one. -/
theorem coboundaries_le_secondCoboundaries :
    K.coboundaries (n + 1) l (l - 1) ≤ K.secondCoboundaries n l := by
  refine sup_le_sup le_rfl (AddSubgroup.map_mono fun x hx => ?_)
  rw [add_sub_cancel_right] at hx
  exact ⟨weight_le (by omega) hx, K.d_mem hx⟩

variable (K) in
/-- The weight spectral sequence **degenerates at the second page**: whatever the weight of an
element, its differential represents zero on the second page. -/
def IsDegenerate : Prop :=
  ∀ n m l, ∀ x ∈ K.cocycles n m l, K.d x ∈ K.secondCoboundaries n l

/-- Isomorphic spectral sequences degenerate together. -/
theorem SpectralEquiv.isDegenerate (S : SpectralEquiv K L) (hK : K.IsDegenerate) :
    L.IsDegenerate := by
  intro n m l y hy
  rcases le_or_gt m l with h | h
  · exact d_mem_secondCoboundaries (cocycles_mono (by omega) le_rfl hy)
  obtain ⟨x, hx, -, hxy⟩ := S.exists_left h hy
  obtain ⟨v, hv, h'⟩ := mem_secondCoboundaries.1 (hK n m l x hx)
  obtain ⟨w, hw, -, hvw⟩ := S.exists_right (by omega) hv
  have : L.d y - L.d w ∈ L.secondCoboundaries n l := coboundaries_le_secondCoboundaries <|
    (S.mem_coboundaries_iff (sub_mem hxy hvw)).1 (mem_coboundaries_of_weight h')
  simpa using add_mem this (d_mem_secondCoboundaries hw)

end FurtherNotions.DeligneWeight.FilteredComplex
