import Canon.Cluster.ExceptionalQuiver
import Canon.Lemmas.Cluster.MutationClass.Orientation
import Canon.Lemmas.Cluster.MutationClass.DerksenOwen.Closed
import Canon.Lemmas.Cluster.MutationClass.EllipticE6.Closed
import Canon.Lemmas.Cluster.MutationClass.EllipticE7.Closed
import Canon.Lemmas.Cluster.MutationClass.EllipticE8.Closed

/-!
# The exceptional diagrams inside the certified classes

Every orientation with oriented triangles of one of the eleven exceptional diagrams is a
principal subquiver, up to reversal, of a certified representative of `E₆^(1,1)`, `E₇^(1,1)`,
`E₈^(1,1)` or `X₇`, and so has a finite mutation class.
-/

namespace Cluster.MutationClass

/-- The distinct edges of the diagram of type `E₆`, with multiplicities. -/
def e6Edges : List Arc :=
  [(0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 4, 1), (2, 5, 1)]

/-- The places of the orientations of the diagram of type `E₆` in the certified class. -/
def e6Places : Trie :=
  (.node (.node (.node (.node (.node (.leaf 0x1c18950005) (.leaf 0x1d14982005)) (.node (.leaf
  0x1c18d16005) (.leaf 0x940c58003))) (.node (.node (.leaf 0x181449c006) (.leaf 0x118c146002))
  (.node (.leaf 0x15c8058001) (.leaf 0x118c494000)))) (.node (.node (.node (.leaf 0x10540d8002)
  (.leaf 0x19c8542006)) (.node (.leaf 0x118c094000) (.leaf 0x15c8c58001))) (.node (.node (.leaf
  0x914c58001) (.leaf 0x984d52001)) (.node (.leaf 0x1d50d82005) (.leaf 0x984c14003))))) (.node
  (.node (.node (.node (.leaf 0x984c16003) (.leaf 0x1d50d80005)) (.node (.leaf 0x984d50001) (.leaf
  0x914c5a001))) (.node (.node (.leaf 0x15c8c5a001) (.leaf 0x118c096000)) (.node (.leaf
  0x19c8540006) (.leaf 0x10540da002)))) (.node (.node (.node (.leaf 0x118c496000) (.leaf
  0x15c805a001)) (.node (.leaf 0x118c144002) (.leaf 0x181449e006))) (.node (.node (.leaf
  0x940c5a003) (.leaf 0x1c18d14005)) (.node (.leaf 0x1d14980005) (.leaf 0x1c18952005))))))

/-- The distinct edges of the diagram of type `E₇`, with multiplicities. -/
def e7Edges : List Arc :=
  [(0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 4, 1), (4, 5, 1), (2, 6, 1)]

/-- The places of the orientations of the diagram of type `E₇` in the certified class. -/
def e7Places : Trie :=
  (.node (.node (.node (.node (.node (.node (.leaf 0xe1441da007) (.leaf 0xe1409d2020)) (.node
  (.leaf 0x1a01cc50023) (.leaf 0x115d8a0e01f))) (.node (.node (.leaf 0x1a01c906023) (.leaf
  0x1205c8d6009)) (.node (.leaf 0xe14499c007) (.leaf 0x19c40c94005)))) (.node (.node (.node (.leaf
  0x14120c5c00d) (.leaf 0x121480da003)) (.node (.leaf 0x19c4c920017) (.leaf 0x1205c8d8011)))
  (.node (.node (.leaf 0x160589d200c) (.leaf 0x146108d8004)) (.node (.leaf 0x1811ca16002) (.leaf
  0x11d484d8000))))) (.node (.node (.node (.node (.leaf 0x121484da003) (.leaf 0x1412085c00d))
  (.node (.leaf 0x1205c0d8011) (.leaf 0xd1d498601b))) (.node (.node (.leaf 0x146100d8004) (.leaf
  0x11c54d8a006)) (.node (.leaf 0x11d480d8000) (.leaf 0x1811ce16002)))) (.node (.node (.node
  (.leaf 0x1214058a008) (.leaf 0x12144d8a001)) (.node (.leaf 0x11c98c54001) (.leaf
  0x11c98414008))) (.node (.node (.leaf 0xd1d8854007) (.leaf 0x12058dd6019)) (.node (.leaf
  0x16109804017) (.leaf 0x1a148c04005)))))) (.node (.node (.node (.node (.node (.leaf
  0x1a148c06005) (.leaf 0x16109806017)) (.node (.leaf 0x12058dd4019) (.leaf 0xd1d8856007))) (.node
  (.node (.leaf 0x11c98416008) (.leaf 0x11c98c56001)) (.node (.leaf 0x12144d88001) (.leaf
  0x12140588008)))) (.node (.node (.node (.leaf 0x1811ce14002) (.leaf 0x11d480da000)) (.node
  (.leaf 0x11c54d88006) (.leaf 0x146100da004))) (.node (.node (.leaf 0xd1d498401b) (.leaf
  0x1205c0da011)) (.node (.leaf 0x1412085e00d) (.leaf 0x121484d8003))))) (.node (.node (.node
  (.node (.leaf 0x11d484da000) (.leaf 0x1811ca14002)) (.node (.leaf 0x146108da004) (.leaf
  0x160589d000c))) (.node (.node (.leaf 0x1205c8da011) (.leaf 0x19c4c922017)) (.node (.leaf
  0x121480d8003) (.leaf 0x14120c5e00d)))) (.node (.node (.node (.leaf 0x19c40c96005) (.leaf
  0xe14499e007)) (.node (.leaf 0x1205c8d4009) (.leaf 0x1a01c904023))) (.node (.node (.leaf
  0x115d8a0c01f) (.leaf 0x1a01cc52023)) (.node (.leaf 0xe1409d0020) (.leaf 0xe1441d8007)))))))

/-- The distinct edges of the diagram of type `E₈`, with multiplicities. -/
def e8Edges : List Arc :=
  [(0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 4, 1), (4, 5, 1), (5, 6, 1), (2, 7, 1)]

/-- The places of the orientations of the diagram of type `E₈` in the certified class. -/
def e8Places : Trie :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf 0x10de24594013) (.leaf 0x11d48218e057))
  (.node (.leaf 0x19016461c05c) (.leaf 0x1c4158ca40d4))) (.node (.node (.leaf 0x192095c640dc)
  (.leaf 0x1d6098c6403f)) (.node (.leaf 0x194411ca00d1) (.leaf 0x1d8414ca003b)))) (.node (.node
  (.node (.leaf 0x151a09c64044) (.leaf 0x195e04ca400f)) (.node (.leaf 0x194a05c240ed) (.leaf
  0x1d8a00c6404c))) (.node (.node (.leaf 0x1901649e205c) (.leaf 0x15e040ca4030)) (.node (.leaf
  0x10de2495a013) (.leaf 0x19d440ca0009))))) (.node (.node (.node (.node (.leaf 0x1519e0864019)
  (.leaf 0x1159e08e4007)) (.node (.leaf 0x15e504e0206d) (.leaf 0x118de04a4028))) (.node (.node
  (.leaf 0xde4205140c5) (.leaf 0x1865148e0083)) (.node (.leaf 0x10da065d6037) (.leaf
  0x11945c8e002b)))) (.node (.node (.node (.leaf 0x1a4860dc2074) (.leaf 0x1650e01c6022)) (.node
  (.leaf 0x181ca4e06070) (.leaf 0x1651c84e0027))) (.node (.node (.leaf 0x1d45a4a0201a) (.leaf
  0x11e1484e4006)) (.node (.leaf 0x1519e4a06003) (.leaf 0x11d9484e0000)))))) (.node (.node (.node
  (.node (.node (.leaf 0x1159e00e4007) (.leaf 0x1519e0c64019)) (.node (.leaf 0x118de00a4028)
  (.leaf 0x15e504a0206d))) (.node (.node (.leaf 0x1865140e0083) (.leaf 0xd85d4a12034)) (.node
  (.leaf 0x11945c0e002b) (.leaf 0x15901cc60091)))) (.node (.node (.node (.leaf 0x1650e09c6022)
  (.leaf 0xd945ca1200a)) (.node (.leaf 0x1651c80e0027) (.leaf 0xda45ca12039))) (.node (.node
  (.leaf 0x11e1480e4006) (.leaf 0x1d45a4e0201a)) (.node (.leaf 0x11d9480e0000) (.leaf
  0x1519e4e06003))))) (.node (.node (.node (.node (.leaf 0xdd900616012) (.leaf 0xdd944a12002))
  (.node (.leaf 0x16491cc6004b) (.leaf 0xde544a12016))) (.node (.node (.leaf 0x11a09cc6400e)
  (.leaf 0x11a09c424043)) (.node (.leaf 0x11949cc60001) (.leaf 0x11949c42000c)))) (.node (.node
  (.node (.leaf 0x114e1c86403e) (.leaf 0x118c1ca16090)) (.node (.leaf 0x1149d8c6000b) (.leaf
  0x1189d442003d))) (.node (.node (.leaf 0x109d94c6003c) (.leaf 0x1a2544810053)) (.node (.leaf
  0x15d90204c051) (.leaf 0x1a1d44810011))))))) (.node (.node (.node (.node (.node (.node (.leaf
  0x1a1d44812011) (.leaf 0x15d90204e051)) (.node (.leaf 0x1a2544812053) (.leaf 0x109d94c6203c)))
  (.node (.node (.leaf 0x1189d442203d) (.leaf 0x1149d8c6200b)) (.node (.leaf 0x118c1ca14090)
  (.leaf 0x114e1c86603e)))) (.node (.node (.node (.leaf 0x11949c42200c) (.leaf 0x11949cc62001))
  (.node (.leaf 0x11a09c426043) (.leaf 0x11a09cc6600e))) (.node (.node (.leaf 0xde544a10016)
  (.leaf 0x16491cc6204b)) (.node (.leaf 0xdd944a10002) (.leaf 0xdd900614012))))) (.node (.node
  (.node (.node (.leaf 0x1519e4e04003) (.leaf 0x11d9480e2000)) (.node (.leaf 0x1d45a4e0001a)
  (.leaf 0x11e1480e6006))) (.node (.node (.leaf 0xda45ca10039) (.leaf 0x1651c80e2027)) (.node
  (.leaf 0xd945ca1000a) (.leaf 0x1650e09c4022)))) (.node (.node (.node (.leaf 0x15901cc62091)
  (.leaf 0x11945c0e202b)) (.node (.leaf 0xd85d4a10034) (.leaf 0x1865140e2083))) (.node (.node
  (.leaf 0x15e504a0006d) (.leaf 0x118de00a6028)) (.node (.leaf 0x1519e0c66019) (.leaf
  0x1159e00e6007)))))) (.node (.node (.node (.node (.node (.leaf 0x11d9484e2000) (.leaf
  0x1519e4a04003)) (.node (.leaf 0x11e1484e6006) (.leaf 0x1d45a4a0001a))) (.node (.node (.leaf
  0x1651c84e2027) (.leaf 0x181ca4e04070)) (.node (.leaf 0x1650e01c4022) (.leaf 0x1a4860dc0074))))
  (.node (.node (.node (.leaf 0x11945c8e202b) (.leaf 0x10da065d4037)) (.node (.leaf
  0x1865148e2083) (.leaf 0xde4205160c5))) (.node (.node (.leaf 0x118de04a6028) (.leaf
  0x15e504e0006d)) (.node (.leaf 0x1159e08e6007) (.leaf 0x1519e0866019))))) (.node (.node (.node
  (.node (.leaf 0x19d440ca2009) (.leaf 0x10de24958013)) (.node (.leaf 0x15e040ca6030) (.leaf
  0x1901649e005c))) (.node (.node (.leaf 0x1d8a00c6604c) (.leaf 0x194a05c260ed)) (.node (.leaf
  0x195e04ca600f) (.leaf 0x151a09c66044)))) (.node (.node (.node (.leaf 0x1d8414ca203b) (.leaf
  0x194411ca20d1)) (.node (.leaf 0x1d6098c6603f) (.leaf 0x192095c660dc))) (.node (.node (.leaf
  0x1c4158ca60d4) (.leaf 0x19016461e05c)) (.node (.leaf 0x11d48218c057) (.leaf
  0x10de24596013))))))))

/-- The distinct edges of the diagram of type `affineE₆`, with multiplicities. -/
def affineE6Edges : List Arc :=
  [(0, 1, 1), (1, 2, 1), (0, 3, 1), (3, 4, 1), (0, 5, 1), (5, 6, 1)]

/-- The places of the orientations of the diagram of type `affineE₆` in the certified class. -/
def affineE6Places : Trie :=
  (.node (.node (.node (.node (.node (.node (.leaf 0x1d18d486000) (.leaf 0x55d18ca002)) (.node
  (.leaf 0x141c984e003) (.leaf 0x1145c188005))) (.node (.node (.leaf 0x1d0558ca002) (.leaf
  0x1d18c540002)) (.node (.leaf 0x119c814c006) (.leaf 0x15019c4a00d)))) (.node (.node (.node
  (.leaf 0x1c94184e003) (.leaf 0x1c91814c006)) (.node (.leaf 0x5c1950c005) (.leaf 0x1c41950800d)))
  (.node (.node (.leaf 0x5d14188005) (.leaf 0x1951c4a00d)) (.node (.leaf 0x19c550800d) (.leaf
  0x5c1914a005))))) (.node (.node (.node (.node (.leaf 0x1d18c54a002) (.leaf 0x1d0558c0002))
  (.node (.leaf 0x11815c8c006) (.leaf 0x151c418a00d))) (.node (.node (.leaf 0x55d18c0002) (.leaf
  0x1d18d480000)) (.node (.leaf 0x115c984c001) (.leaf 0x1505c18e005)))) (.node (.node (.node
  (.leaf 0x1519c8c006) (.leaf 0x1c91584c001)) (.node (.leaf 0x1c98514e001) (.leaf 0x15c918e006)))
  (.node (.node (.leaf 0x1c55018a00d) (.leaf 0x5d5018e005)) (.node (.leaf 0x1c81518e006) (.leaf
  0x1c98540c003)))))) (.node (.node (.node (.node (.node (.leaf 0x1c98540e003) (.leaf
  0x1c81518c006)) (.node (.leaf 0x5d5018c005) (.leaf 0x1c55018800d))) (.node (.node (.leaf
  0x15c918c006) (.leaf 0x1c98514c001)) (.node (.leaf 0x1c91584e001) (.leaf 0x1519c8e006)))) (.node
  (.node (.node (.leaf 0x1505c18c005) (.leaf 0x115c984e001)) (.node (.leaf 0x1d18d482000) (.leaf
  0x55d18c2002))) (.node (.node (.leaf 0x151c418800d) (.leaf 0x11815c8e006)) (.node (.leaf
  0x1d0558c2002) (.leaf 0x1d18c548002))))) (.node (.node (.node (.node (.leaf 0x5c19148005) (.leaf
  0x19c550a00d)) (.node (.leaf 0x1951c4800d) (.leaf 0x5d1418a005))) (.node (.node (.leaf
  0x1c41950a00d) (.leaf 0x5c1950e005)) (.node (.leaf 0x1c91814e006) (.leaf 0x1c94184c003))))
  (.node (.node (.node (.leaf 0x15019c4800d) (.leaf 0x119c814e006)) (.node (.leaf 0x1d18c542002)
  (.leaf 0x1d0558c8002))) (.node (.node (.leaf 0x1145c18a005) (.leaf 0x141c984c003)) (.node (.leaf
  0x55d18c8002) (.leaf 0x1d18d484000)))))))

/-- The distinct edges of the diagram of type `affineE₇`, with multiplicities. -/
def affineE7Edges : List Arc :=
  [(0, 1, 1), (0, 2, 1), (2, 3, 1), (3, 4, 1), (0, 5, 1), (5, 6, 1), (6, 7, 1)]

/-- The places of the orientations of the diagram of type `affineE₇` in the certified class. -/
def affineE7Places : Trie :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf 0x218dd4906000) (.leaf 0x611d8d4a004))
  (.node (.leaf 0x1c5a14d0a013) (.leaf 0x218c55d00010))) (.node (.node (.leaf 0x1c421498e005)
  (.leaf 0x209811d4c018)) (.node (.leaf 0x15d80e10801f) (.leaf 0x15d80e104021)))) (.node (.node
  (.node (.leaf 0x1d8c6114a004) (.leaf 0x2099c5500012)) (.node (.leaf 0x611c9940033) (.leaf
  0x214dc5900013))) (.node (.node (.leaf 0x15e0590c019) (.leaf 0x2099c150c02a)) (.node (.leaf
  0x11d6018c804e) (.leaf 0x2140c519c04f))))) (.node (.node (.node (.node (.leaf 0x214dc590a013)
  (.leaf 0x1c9861140033)) (.node (.leaf 0x2099c550e012) (.leaf 0x1d8c61140004))) (.node (.node
  (.leaf 0x2141c9906008) (.leaf 0x18a05d4e00b)) (.node (.leaf 0x145201d8a023) (.leaf
  0x11a05d4a03e)))) (.node (.node (.node (.leaf 0x55e18d00010) (.leaf 0x1c5a14d00013)) (.node
  (.leaf 0x611d8d40004) (.leaf 0x218dd4900000))) (.node (.node (.leaf 0x208415d8e00a) (.leaf
  0x1c9a1450c001)) (.node (.leaf 0x11da144c8007) (.leaf 0x2109c4158017)))))) (.node (.node (.node
  (.node (.node (.leaf 0x2149c418e005) (.leaf 0x205815d0c019)) (.node (.leaf 0x1c9a14106008)
  (.leaf 0x15e0858e00a))) (.node (.node (.leaf 0x56011d8c002) (.leaf 0x205811d4c00c)) (.node
  (.leaf 0x60815d8c02c) (.leaf 0x214411d88030)))) (.node (.node (.node (.leaf 0x11e0994c018)
  (.leaf 0x1c160990c02a)) (.node (.leaf 0x205c1894e00b) (.leaf 0x2145c990c001))) (.node (.node
  (.leaf 0x11e0594c00c) (.leaf 0x2099c550c006)) (.node (.leaf 0x11d6058c801b) (.leaf
  0x15c6099202c))))) (.node (.node (.node (.node (.leaf 0xe15d90801f) (.leaf 0x20191d4c804e))
  (.node (.leaf 0x201d4518a023) (.leaf 0x21451d8c8007))) (.node (.node (.leaf 0x15c6098c02c)
  (.leaf 0x20591d4c801b)) (.node (.leaf 0x2059c150a02b) (.leaf 0x11e0594a00c)))) (.node (.node
  (.node (.leaf 0xe15d904021) (.leaf 0xc521419c04f)) (.node (.leaf 0x205c1194a03e) (.leaf
  0x1c4210958017))) (.node (.node (.leaf 0x11e14588030) (.leaf 0x60815d9202c)) (.node (.leaf
  0x205811d4a00c) (.leaf 0x56011d8a002))))))) (.node (.node (.node (.node (.node (.node (.leaf
  0x56011d88002) (.leaf 0x205811d4800c)) (.node (.leaf 0x60815d9002c) (.leaf 0x11e1458a030)))
  (.node (.node (.leaf 0x1c421095a017) (.leaf 0x205c1194803e)) (.node (.leaf 0xc521419e04f) (.leaf
  0xe15d906021)))) (.node (.node (.node (.leaf 0x11e0594800c) (.leaf 0x2059c150802b)) (.node
  (.leaf 0x20591d4ca01b) (.leaf 0x15c6098e02c))) (.node (.node (.leaf 0x21451d8ca007) (.leaf
  0x201d45188023)) (.node (.leaf 0x20191d4ca04e) (.leaf 0xe15d90a01f))))) (.node (.node (.node
  (.node (.leaf 0x15c6099002c) (.leaf 0x11d6058ca01b)) (.node (.leaf 0x2099c550e006) (.leaf
  0x11e0594e00c))) (.node (.node (.leaf 0x2145c990e001) (.leaf 0x205c1894c00b)) (.node (.leaf
  0x1c160990e02a) (.leaf 0x11e0994e018)))) (.node (.node (.node (.leaf 0x214411d8a030) (.leaf
  0x60815d8e02c)) (.node (.leaf 0x205811d4e00c) (.leaf 0x56011d8e002))) (.node (.node (.leaf
  0x15e0858c00a) (.leaf 0x1c9a14104008)) (.node (.leaf 0x205815d0e019) (.leaf 0x2149c418c005))))))
  (.node (.node (.node (.node (.node (.leaf 0x2109c415a017) (.leaf 0x11da144ca007)) (.node (.leaf
  0x1c9a1450e001) (.leaf 0x208415d8c00a))) (.node (.node (.leaf 0x218dd4902000) (.leaf
  0x611d8d42004)) (.node (.leaf 0x1c5a14d02013) (.leaf 0x55e18d02010)))) (.node (.node (.node
  (.leaf 0x11a05d4803e) (.leaf 0x145201d88023)) (.node (.leaf 0x18a05d4c00b) (.leaf
  0x2141c9904008))) (.node (.node (.leaf 0x1d8c61142004) (.leaf 0x2099c550c012)) (.node (.leaf
  0x1c9861142033) (.leaf 0x214dc5908013))))) (.node (.node (.node (.node (.leaf 0x2140c519e04f)
  (.leaf 0x11d6018ca04e)) (.node (.leaf 0x2099c150e02a) (.leaf 0x15e0590e019))) (.node (.node
  (.leaf 0x214dc5902013) (.leaf 0x611c9942033)) (.node (.leaf 0x2099c5502012) (.leaf
  0x1d8c61148004)))) (.node (.node (.node (.leaf 0x15d80e106021) (.leaf 0x15d80e10a01f)) (.node
  (.leaf 0x209811d4e018) (.leaf 0x1c421498c005))) (.node (.node (.leaf 0x218c55d02010) (.leaf
  0x1c5a14d08013)) (.node (.leaf 0x611d8d48004) (.leaf 0x218dd4904000))))))))

/-- The distinct edges of the diagram of type `affineE₈`, with multiplicities. -/
def affineE8Edges : List Arc :=
  [(0, 1, 1), (0, 2, 1), (2, 3, 1), (0, 4, 1), (4, 5, 1), (5, 6, 1), (6, 7, 1), (7, 8, 1)]

/-- The places of the orientations of the diagram of type `affineE₈` in the certified class. -/
def affineE8Places : Trie :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0x25d94a0d06000) (.leaf
  0x65d8e114a008)) (.node (.leaf 0x1c658e114a02a) (.leaf 0x5a5ce114a026))) (.node (.node (.leaf
  0x218651cd4a08f) (.leaf 0x60a55d18e08a)) (.node (.leaf 0x1c5a520d4a08b) (.leaf
  0x59e520d4a084)))) (.node (.node (.node (.leaf 0x25945e0d0a02b) (.leaf 0x209a505d40093)) (.node
  (.leaf 0x1ca45a114e160) (.leaf 0x5a49e114e15f))) (.node (.node (.leaf 0x25855e0d0a089) (.leaf
  0x20a5905d4008e)) (.node (.leaf 0x20559e4d0a029) (.leaf 0x559e24d0a007))))) (.node (.node (.node
  (.node (.leaf 0x25d442098e009) (.leaf 0x24521c194c032)) (.node (.leaf 0x649e019500ab) (.leaf
  0x1a4860dd20a6))) (.node (.node (.leaf 0x2541c6098e0cd) (.leaf 0x2064dc19500fa)) (.node (.leaf
  0x2015c6498e04d) (.leaf 0x15e06498e00f)))) (.node (.node (.node (.leaf 0x25841609ce03b) (.leaf
  0x245e14190c0d3)) (.node (.leaf 0x201c96458e0df) (.leaf 0x1609a45ce03f))) (.node (.node (.leaf
  0x20415a49ce0d4) (.leaf 0x24a1941d0c0d7)) (.node (.leaf 0x24095d8d06116) (.leaf
  0x25d480d920057)))))) (.node (.node (.node (.node (.node (.leaf 0x559e24d00007) (.leaf
  0x20559e4d00029)) (.node (.leaf 0x20a5905d4e08e) (.leaf 0x25855e0d00089))) (.node (.node (.leaf
  0x1209d4da40b5) (.leaf 0x1ca45a1140160)) (.node (.leaf 0x209a505d4e093) (.leaf
  0x25945e0d0002b)))) (.node (.node (.node (.leaf 0x11e0d49a4036) (.leaf 0x1c5a520d4008b)) (.node
  (.leaf 0x60a55d18008a) (.leaf 0x218651cd4008f))) (.node (.node (.leaf 0x5a5ce1140026) (.leaf
  0x1c658e114002a)) (.node (.leaf 0x65d8e1140008) (.leaf 0x25d94a0d00000))))) (.node (.node (.node
  (.node (.leaf 0x25d90160c6012) (.leaf 0x240da1055c05a)) (.node (.leaf 0x2064c81d920f7) (.leaf
  0x25019e094c094))) (.node (.node (.leaf 0x164de099004a) (.leaf 0x1c24da095004f)) (.node (.leaf
  0x2456081d8e010) (.leaf 0x25949e050c001)))) (.node (.node (.node (.leaf 0x121da494c0d2) (.leaf
  0x2019d6490c0e1)) (.node (.leaf 0x2460941d8e040) (.leaf 0x2549da050c00b))) (.node (.node (.leaf
  0x1e196490c0d8) (.leaf 0x249d96050c03c)) (.node (.leaf 0x121d9644c80d5) (.leaf
  0x25d900c560051))))))) (.node (.node (.node (.node (.node (.node (.leaf 0x261d45018a011) (.leaf
  0x240da15d08054)) (.node (.leaf 0x249d9601060d6) (.leaf 0x2500e19d48106))) (.node (.node (.leaf
  0x2589d6010603d) (.leaf 0x245c9019600dd)) (.node (.leaf 0x20164985ce164) (.leaf
  0x258c1d6108090)))) (.node (.node (.node (.leaf 0x25949e010600c) (.leaf 0x2451c81960045)) (.node
  (.leaf 0x649cc19600f0) (.leaf 0x164de058a0eb))) (.node (.node (.leaf 0x25412185ca066) (.leaf
  0x2025895d0c068)) (.node (.leaf 0x2411e1458a017) (.leaf 0x25d94520c8002))))) (.node (.node
  (.node (.node (.leaf 0x119e4614c003) (.leaf 0x2451a01d4c018)) (.node (.leaf 0x1c2546099206a)
  (.leaf 0x1658609d2071))) (.node (.node (.leaf 0x2501c945a20ca) (.leaf 0x2024995d0c0cc)) (.node
  (.leaf 0x241209459e03a) (.leaf 0x25945d20c800a)))) (.node (.node (.node (.leaf 0x25901e054e091)
  (.leaf 0x2056481d8c166)) (.node (.leaf 0x241c9505a20b8) (.leaf 0x2585d520c8034))) (.node (.node
  (.leaf 0x25411e058e142) (.leaf 0x245d9520c80b3)) (.node (.leaf 0x20119e454e069) (.leaf
  0x119e2454e019)))))) (.node (.node (.node (.node (.node (.leaf 0xde255904013) (.leaf
  0x240de1590405b)) (.node (.leaf 0x202505d94a11d) (.leaf 0x2500e19d44121))) (.node (.node (.leaf
  0x12096459c0dc) (.leaf 0x201892455c211)) (.node (.leaf 0x245e14190a1fb) (.leaf
  0x254412099c0d1)))) (.node (.node (.node (.leaf 0x11a0a455c044) (.leaf 0x2011ca45580ee)) (.node
  (.leaf 0x20649c194e22b) (.leaf 0x25018a055c1f0))) (.node (.node (.leaf 0x2500e1d94a121) (.leaf
  0x2025059d4c11d)) (.node (.leaf 0x240de1950a05b) (.leaf 0xde25950a013))))) (.node (.node (.node
  (.node (.leaf 0x119e24548019) (.leaf 0x20119e4548069)) (.node (.leaf 0x2065481d92138) (.leaf
  0x25411e0588142))) (.node (.node (.leaf 0x2549c51a0e1b4) (.leaf 0x20245d95081e4)) (.node (.leaf
  0x240dc559220c4) (.leaf 0xda055d26037)))) (.node (.node (.node (.leaf 0x25d44d1a0a0b9) (.leaf
  0x1c164a058c147)) (.node (.leaf 0x20a45c194e149) (.leaf 0xe0519d660b6))) (.node (.node (.leaf
  0x1658609cc071) (.leaf 0x1c2546098c06a)) (.node (.leaf 0x2451a01d4a018) (.leaf
  0x119e4614a003)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0x119e46148003)
  (.leaf 0x2451a01d48018)) (.node (.leaf 0x1c2546098e06a) (.leaf 0x1658609ce071))) (.node (.node
  (.leaf 0xe0519d640b6) (.leaf 0x20a45c194c149)) (.node (.leaf 0x1c164a058e147) (.leaf
  0x25d44d1a080b9)))) (.node (.node (.node (.leaf 0xda055d24037) (.leaf 0x240dc559200c4)) (.node
  (.leaf 0x20245d950a1e4) (.leaf 0x2549c51a0c1b4))) (.node (.node (.leaf 0x25411e058a142) (.leaf
  0x2065481d90138)) (.node (.leaf 0x20119e454a069) (.leaf 0x119e2454a019))))) (.node (.node (.node
  (.node (.leaf 0xde259508013) (.leaf 0x240de1950805b)) (.node (.leaf 0x2025059d4e11d) (.leaf
  0x2500e1d948121))) (.node (.node (.leaf 0x25018a055e1f0) (.leaf 0x20649c194c22b)) (.node (.leaf
  0x2011ca455a0ee) (.leaf 0x11a0a455e044)))) (.node (.node (.node (.leaf 0x254412099e0d1) (.leaf
  0x245e1419081fb)) (.node (.leaf 0x201892455e211) (.leaf 0x12096459e0dc))) (.node (.node (.leaf
  0x2500e19d46121) (.leaf 0x202505d94811d)) (.node (.leaf 0x240de1590605b) (.leaf
  0xde255906013)))))) (.node (.node (.node (.node (.node (.leaf 0x119e2454c019) (.leaf
  0x20119e454c069)) (.node (.leaf 0x245d9520ca0b3) (.leaf 0x25411e058c142))) (.node (.node (.leaf
  0x2585d520ca034) (.leaf 0x241c9505a00b8)) (.node (.leaf 0x2056481d8e166) (.leaf
  0x25901e054c091)))) (.node (.node (.node (.leaf 0x25945d20ca00a) (.leaf 0x241209459c03a)) (.node
  (.leaf 0x2024995d0e0cc) (.leaf 0x2501c945a00ca))) (.node (.node (.leaf 0x1658609d0071) (.leaf
  0x1c2546099006a)) (.node (.leaf 0x2451a01d4e018) (.leaf 0x119e4614e003))))) (.node (.node (.node
  (.node (.leaf 0x25d94520ca002) (.leaf 0x2411e14588017)) (.node (.leaf 0x2025895d0e068) (.leaf
  0x25412185c8066))) (.node (.node (.leaf 0x164de05880eb) (.leaf 0x649cc19620f0)) (.node (.leaf
  0x2451c81962045) (.leaf 0x25949e010400c)))) (.node (.node (.node (.leaf 0x258c1d610a090) (.leaf
  0x20164985cc164)) (.node (.leaf 0x245c9019620dd) (.leaf 0x2589d6010403d))) (.node (.node (.leaf
  0x2500e19d4a106) (.leaf 0x249d9601040d6)) (.node (.leaf 0x240da15d0a054) (.leaf
  0x261d450188011))))))) (.node (.node (.node (.node (.node (.node (.leaf 0x25d900c562051) (.leaf
  0x121d9644ca0d5)) (.node (.leaf 0x249d96050e03c) (.leaf 0x1e196490e0d8))) (.node (.node (.leaf
  0x2549da050e00b) (.leaf 0x2460941d8c040)) (.node (.leaf 0x2019d6490e0e1) (.leaf
  0x121da494e0d2)))) (.node (.node (.node (.leaf 0x25949e050e001) (.leaf 0x2456081d8c010)) (.node
  (.leaf 0x1c24da095204f) (.leaf 0x164de099204a))) (.node (.node (.leaf 0x25019e094e094) (.leaf
  0x2064c81d900f7)) (.node (.leaf 0x240da1055e05a) (.leaf 0x25d90160c4012))))) (.node (.node
  (.node (.node (.leaf 0x25d94a0d02000) (.leaf 0x65d8e1142008)) (.node (.leaf 0x1c658e114202a)
  (.leaf 0x5a5ce1142026))) (.node (.node (.leaf 0x218651cd4208f) (.leaf 0x60a55d18208a)) (.node
  (.leaf 0x1c5a520d4208b) (.leaf 0x11e0d49a6036)))) (.node (.node (.node (.leaf 0x25945e0d0202b)
  (.leaf 0x209a505d4c093)) (.node (.leaf 0x1ca45a1142160) (.leaf 0x1209d4da60b5))) (.node (.node
  (.leaf 0x25855e0d02089) (.leaf 0x20a5905d4c08e)) (.node (.leaf 0x20559e4d02029) (.leaf
  0x559e24d02007)))))) (.node (.node (.node (.node (.node (.leaf 0x25d480d922057) (.leaf
  0x24095d8d04116)) (.node (.leaf 0x24a1941d0e0d7) (.leaf 0x20415a49cc0d4))) (.node (.node (.leaf
  0x1609a45cc03f) (.leaf 0x201c96458c0df)) (.node (.leaf 0x245e14190e0d3) (.leaf
  0x25841609cc03b)))) (.node (.node (.node (.leaf 0x15e06498c00f) (.leaf 0x2015c6498c04d)) (.node
  (.leaf 0x2064dc19520fa) (.leaf 0x2541c6098c0cd))) (.node (.node (.leaf 0x1a4860dd00a6) (.leaf
  0x649e019520ab)) (.node (.leaf 0x24521c194e032) (.leaf 0x25d442098c009))))) (.node (.node (.node
  (.node (.leaf 0x559e24d08007) (.leaf 0x20559e4d08029)) (.node (.leaf 0x20a5905d4208e) (.leaf
  0x25855e0d08089))) (.node (.node (.leaf 0x5a49e114c15f) (.leaf 0x1ca45a114c160)) (.node (.leaf
  0x209a505d42093) (.leaf 0x25945e0d0802b)))) (.node (.node (.node (.leaf 0x59e520d48084) (.leaf
  0x1c5a520d4808b)) (.node (.leaf 0x60a55d18c08a) (.leaf 0x218651cd4808f))) (.node (.node (.leaf
  0x5a5ce1148026) (.leaf 0x1c658e114802a)) (.node (.leaf 0x65d8e1148008) (.leaf
  0x25d94a0d04000)))))))))

/-- The distinct edges of the diagram of type `ellipticE₆`, with multiplicities. -/
def ellipticE6Edges : List Arc :=
  [(0, 1, 2), (0, 2, 1), (1, 2, 1), (2, 3, 1), (0, 4, 1), (1, 4, 1), (4, 5, 1), (0, 6, 1), (1, 6, 1), (6, 7, 1)]

/-- The places of the orientations of the diagram of type `ellipticE₆` in the certified class. -/
def ellipticE6Places : Trie :=
  (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.node (.node (.node (.leaf 0) (.leaf 0))
  (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.node (.leaf 0x1d18d4842000) (.leaf
  0x55d18c82002)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.node (.leaf
  0x1d0558c82002) (.leaf 0x1d18c5408002)) (.leaf 0)))) (.leaf 0))) (.node (.node (.leaf 0) (.leaf
  0)) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.node (.leaf 0x1d18c5482002) (.leaf
  0x1d0558c08002)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.node (.leaf
  0x55d18c08002) (.leaf 0x1d18d4804000)) (.leaf 0)))) (.leaf 0)))) (.leaf 0))) (.node (.node
  (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf
  0x1d18d4806000) (.leaf 0x55d18c0a002))) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0)
  (.node (.leaf 0x1d0558c0a002) (.leaf 0x1d18c5480002))) (.node (.leaf 0) (.leaf 0))))) (.node
  (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf
  0x1d18c540a002) (.leaf 0x1d0558c80002))) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0)
  (.node (.leaf 0x55d18c80002) (.leaf 0x1d18d4840000))) (.node (.leaf 0) (.leaf 0))))) (.node
  (.leaf 0) (.leaf 0))))) (.node (.leaf 0) (.leaf 0))))

/-- The distinct edges of the diagram of type `ellipticE₇`, with multiplicities. -/
def ellipticE7Edges : List Arc :=
  [(0, 1, 2), (0, 2, 1), (1, 2, 1), (0, 3, 1), (1, 3, 1), (3, 4, 1), (4, 5, 1), (0, 6, 1), (1, 6, 1), (6, 7, 1), (7, 8, 1)]

/-- The places of the orientations of the diagram of type `ellipticE₇` in the certified class. -/
def ellipticE7Places : Trie :=
  (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node
  (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.node (.node (.leaf 0x218dd49042000)
  (.leaf 0x611d8d482004)) (.node (.leaf 0x1c5a14d082013) (.leaf 0x218c55d008010))) (.leaf 0)))
  (.node (.node (.leaf 0) (.leaf 0)) (.node (.node (.node (.leaf 0x1d8c611482004) (.leaf
  0x2099c5500c012)) (.node (.leaf 0x611c9940c033) (.leaf 0x214dc59008013))) (.leaf 0)))) (.node
  (.node (.node (.leaf 0) (.leaf 0)) (.node (.node (.node (.leaf 0x214dc59082013) (.leaf
  0x1c9861140c033)) (.node (.leaf 0x2099c550c2012) (.leaf 0x1d8c611408004))) (.leaf 0))) (.node
  (.node (.leaf 0) (.leaf 0)) (.node (.node (.node (.leaf 0x55e18d008010) (.leaf 0x1c5a14d008013))
  (.node (.leaf 0x611d8d408004) (.leaf 0x218dd49004000))) (.leaf 0))))) (.leaf 0))) (.leaf 0)))
  (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node
  (.node (.leaf 0x218dd49006000) (.leaf 0x611d8d40a004)) (.node (.leaf 0x1c5a14d00a013) (.leaf
  0x218c55d080010)))) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.node (.node (.leaf
  0x1d8c61140a004) (.leaf 0x2099c550c0012)) (.node (.leaf 0x611c994c0033) (.leaf
  0x214dc59080013)))) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.node (.node
  (.leaf 0x214dc5900a013) (.leaf 0x1c986114c0033)) (.node (.leaf 0x2099c5500e012) (.leaf
  0x1d8c611480004)))) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.node (.node (.leaf
  0x55e18d080010) (.leaf 0x1c5a14d080013)) (.node (.leaf 0x611d8d480004) (.leaf
  0x218dd49040000)))) (.node (.leaf 0) (.leaf 0)))))) (.node (.leaf 0) (.leaf 0)))) (.node (.leaf
  0) (.leaf 0))))

/-- The distinct edges of the diagram of type `ellipticE₈`, with multiplicities. -/
def ellipticE8Edges : List Arc :=
  [(0, 1, 2), (0, 2, 1), (1, 2, 1), (0, 3, 1), (1, 3, 1), (3, 4, 1), (0, 5, 1), (1, 5, 1), (5, 6, 1), (6, 7, 1), (7, 8, 1), (8, 9, 1)]

/-- The places of the orientations of the diagram of type `ellipticE₈` in the certified class. -/
def ellipticE8Places : Trie :=
  (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node
  (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.node (.node (.node (.node (.leaf
  0x25d94a0d042000) (.leaf 0x65d8e11482008)) (.node (.leaf 0x1c658e1148202a) (.leaf
  0x5a5ce11482026))) (.node (.node (.leaf 0x218651cd48208f) (.leaf 0x60a55d18c208a)) (.node (.leaf
  0x1c5a520d48208b) (.leaf 0x59e520d482084)))) (.node (.node (.node (.leaf 0x25945e0d08202b)
  (.leaf 0x209a505d40c093)) (.node (.leaf 0x1ca45a114c2160) (.leaf 0x5a49e114c215f))) (.node
  (.node (.leaf 0x25855e0d082089) (.leaf 0x20a5905d40c08e)) (.node (.leaf 0x20559e4d082029) (.leaf
  0x559e24d082007))))) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.node (.node (.node
  (.node (.leaf 0x559e24d008007) (.leaf 0x20559e4d008029)) (.node (.leaf 0x20a5905d4c208e) (.leaf
  0x25855e0d008089))) (.node (.node (.leaf 0x5a49e1140c15f) (.leaf 0x1ca45a1140c160)) (.node
  (.leaf 0x209a505d4c2093) (.leaf 0x25945e0d00802b)))) (.node (.node (.node (.leaf
  0x59e520d408084) (.leaf 0x1c5a520d40808b)) (.node (.leaf 0x60a55d180c08a) (.leaf
  0x218651cd40808f))) (.node (.node (.leaf 0x5a5ce11408026) (.leaf 0x1c658e1140802a)) (.node
  (.leaf 0x65d8e11408008) (.leaf 0x25d94a0d004000))))) (.leaf 0)))) (.leaf 0))) (.leaf 0))) (.node
  (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node
  (.node (.leaf 0x25d94a0d006000) (.leaf 0x65d8e1140a008)) (.node (.leaf 0x1c658e1140a02a) (.leaf
  0x5a5ce1140a026))) (.node (.node (.leaf 0x218651cd40a08f) (.leaf 0x60a55d180e08a)) (.node (.leaf
  0x1c5a520d40a08b) (.leaf 0x59e520d40a084)))) (.node (.node (.node (.leaf 0x25945e0d00a02b)
  (.leaf 0x209a505d4c0093)) (.node (.leaf 0x1ca45a1140e160) (.leaf 0x5a49e1140e15f))) (.node
  (.node (.leaf 0x25855e0d00a089) (.leaf 0x20a5905d4c008e)) (.node (.leaf 0x20559e4d00a029) (.leaf
  0x559e24d00a007)))))) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.node (.node (.node
  (.node (.leaf 0x559e24d080007) (.leaf 0x20559e4d080029)) (.node (.leaf 0x20a5905d40e08e) (.leaf
  0x25855e0d080089))) (.node (.node (.leaf 0x5a49e114c015f) (.leaf 0x1ca45a114c0160)) (.node
  (.leaf 0x209a505d40e093) (.leaf 0x25945e0d08002b)))) (.node (.node (.node (.leaf
  0x59e520d480084) (.leaf 0x1c5a520d48008b)) (.node (.leaf 0x60a55d18c008a) (.leaf
  0x218651cd48008f))) (.node (.node (.leaf 0x5a5ce11480026) (.leaf 0x1c658e1148002a)) (.node
  (.leaf 0x65d8e11480008) (.leaf 0x25d94a0d040000)))))) (.node (.leaf 0) (.leaf 0))))) (.node
  (.leaf 0) (.leaf 0)))) (.node (.leaf 0) (.leaf 0))))

/-- The distinct edges of the diagram of type `X₆`, with multiplicities. -/
def x6Edges : List Arc :=
  [(1, 2, 2), (3, 4, 2), (0, 1, 1), (0, 2, 1), (0, 3, 1), (0, 4, 1), (0, 5, 1)]

/-- The places of the orientations of the diagram of type `X₆` in the certified class. -/
def x6Places : Trie :=
  (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0x94500e000) (.leaf
  0x85410c000))) (.node (.leaf 0) (.leaf 0)))) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf
  0) (.node (.node (.leaf 0) (.leaf 0)) (.node (.node (.leaf 0x85500e000) (.leaf 0x94410c000))
  (.leaf 0)))) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node
  (.node (.node (.leaf 0) (.node (.leaf 0x94410e000) (.leaf 0x85500c000))) (.node (.leaf 0) (.leaf
  0))) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.node (.node (.leaf 0) (.leaf 0))
  (.node (.node (.leaf 0x85410e000) (.leaf 0x94500c000)) (.leaf 0))) (.leaf 0)))))

/-- The distinct edges of the diagram of type `X₇`, with multiplicities. -/
def x7Edges : List Arc :=
  [(1, 2, 2), (3, 4, 2), (5, 6, 2), (0, 1, 1), (0, 2, 1), (0, 3, 1), (0, 4, 1), (0, 5, 1), (0, 6, 1)]

/-- The places of the orientations of the diagram of type `X₇` in the certified class. -/
def x7Places : Trie :=
  (.node (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0)
  (.leaf 0x985410c000)) (.node (.leaf 0) (.leaf 0)))) (.node (.leaf 0) (.leaf 0)))) (.node (.leaf
  0) (.leaf 0))) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf
  0)) (.node (.leaf 0x1885410c000) (.leaf 0)))) (.node (.leaf 0) (.leaf 0)))) (.node (.leaf 0)
  (.leaf 0)))) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf 0)) (.node (.node
  (.node (.leaf 0) (.leaf 0x994410c000)) (.node (.leaf 0) (.leaf 0))) (.leaf 0)))) (.node (.leaf
  0) (.leaf 0))) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf 0)) (.node (.node (.node
  (.leaf 0) (.leaf 0)) (.node (.leaf 0x1894410c000) (.leaf 0))) (.leaf 0)))) (.node (.leaf 0)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.node (.node (.leaf 0)
  (.node (.node (.leaf 0) (.leaf 0x985500c000)) (.node (.leaf 0) (.leaf 0)))) (.node (.leaf 0)
  (.leaf 0))) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.node (.node (.leaf 0) (.node
  (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0x1885500c000) (.leaf 0)))) (.node (.leaf 0) (.leaf
  0))) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.node (.node (.leaf 0)
  (.leaf 0)) (.node (.node (.node (.leaf 0) (.leaf 0x994500c000)) (.node (.leaf 0) (.leaf 0)))
  (.leaf 0))) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.node (.node (.leaf 0) (.leaf
  0)) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0x1894500c000) (.leaf 0))) (.leaf
  0))) (.leaf 0))))))

/-- An orientation of a diagram given by a list of edges has a finite class if its certificate
passes. -/
theorem isMutationFinite_of_diagram (t : ExceptionalType) {n : ℕ} {T : Trie} (es : List Arc) (C : Trie)
    (hT : Certified n T T)
    (hg : (List.range t.rank).all (fun i => (List.range t.rank).all fun j =>
      (t.edges.count (i, j) + t.edges.count (j, i)) == count es i j + count es j i) = true)
    (hv : validDiagram t.rank es = true) (hs : search n t.rank T es [] C = true)
    {B : Matrix (Fin t.rank) (Fin t.rank) ℤ}
    (hB : ∀ i j, B j i = -B i j ∧ |B i j| = t.graph i j)
    (hcyc : ∀ i j k, 0 < B i j → 0 < B j k → ¬ 0 < B i k) : IsMutationFinite B :=
  isMutationFinite_of_search hT hv hs (fun i j => (hB i j).1)
    (fun i j => by
      simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hg
      rw [(hB i j).2, ← hg i i.2 j j.2]
      rfl) hcyc

/-- An exceptional quiver on the standard vertex set has a finite mutation class. -/
theorem isMutationFinite_exceptional : ∀ (t : ExceptionalType)
    {B : Matrix (Fin t.rank) (Fin t.rank) ℤ}, (∀ i j, B j i = -B i j ∧ |B i j| = t.graph i j) →
    (∀ i j k, 0 < B i j → 0 < B j k → ¬ 0 < B i k) → IsMutationFinite B
  | .E₆, _, hB, hcyc => isMutationFinite_of_diagram .E₆ e6Edges e6Places EllipticE6.certified
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hB hcyc
  | .E₇, _, hB, hcyc => isMutationFinite_of_diagram .E₇ e7Edges e7Places EllipticE7.certified
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hB hcyc
  | .E₈, _, hB, hcyc => isMutationFinite_of_diagram .E₈ e8Edges e8Places EllipticE8.certified
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hB hcyc
  | .affineE₆, _, hB, hcyc => isMutationFinite_of_diagram .affineE₆ affineE6Edges affineE6Places EllipticE6.certified
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hB hcyc
  | .affineE₇, _, hB, hcyc => isMutationFinite_of_diagram .affineE₇ affineE7Edges affineE7Places EllipticE7.certified
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hB hcyc
  | .affineE₈, _, hB, hcyc => isMutationFinite_of_diagram .affineE₈ affineE8Edges affineE8Places EllipticE8.certified
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hB hcyc
  | .ellipticE₆, _, hB, hcyc => isMutationFinite_of_diagram .ellipticE₆ ellipticE6Edges ellipticE6Places EllipticE6.certified
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hB hcyc
  | .ellipticE₇, _, hB, hcyc => isMutationFinite_of_diagram .ellipticE₇ ellipticE7Edges ellipticE7Places EllipticE7.certified
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hB hcyc
  | .ellipticE₈, _, hB, hcyc => isMutationFinite_of_diagram .ellipticE₈ ellipticE8Edges ellipticE8Places EllipticE8.certified
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hB hcyc
  | .X₆, _, hB, hcyc => isMutationFinite_of_diagram .X₆ x6Edges x6Places DerksenOwen.certified
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hB hcyc
  | .X₇, _, hB, hcyc => isMutationFinite_of_diagram .X₇ x7Edges x7Places DerksenOwen.certified
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hB hcyc

end Cluster.MutationClass
